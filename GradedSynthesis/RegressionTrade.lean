import GradedSynthesis.Endpoint.Implemented

/-!
# Regression tests: the batched circuit of Proposition E.1

The circuit returned by the implemented trade-off compiler (`implementedTradeStatement`) is the
amplified word of the batched selection `Algo.X.batX N p xs`. With `d = 2^{q(N)}` the batches have
`2^b = min(P, d²)` programs, `P = 2^{k+1}` the least power of two at least `p + 3`. The tests are
symbolic in `N`: the precisions `d² − 3` and `d² − 2` are never evaluated.

* **One group** at the boundary `p = d² − 3` (`P = d²`): the batch width is `2 q`, the depth is
  zero, the temporaries are those of one selection circuit, and the batched circuit **is** the
  circuit `selX` of the compiler of Theorem 2.2 (`batX_oneGroup`).
* **Two groups** at `p = d² − 2` (`P = 2 d²`): depth one, the two batches share their temporaries
  and add two masked mode bits (`tBat = 2 + t₀`), and the circuit is the doubled selection of the
  selection circuits of the programs `xs (progIdx y)` and `xs (d² + progIdx y)`: the second
  batch reads the second half of the programs through the address identity
  (`batX_twoGroups`), with `8` more Toffolis and `12` more operations than the two batches.
* **A larger tree** at `p = 2^{2q + j} − 3`: depth `j`, `2^j` batches of `d²` programs sharing
  `2 j + t₀` temporaries (`params_tree`).
* **Disabled and adjoint modes**: on the disabled mode `(0,0)` the coherent selection implemented by
  every batched circuit acts as the identity, and on the adjoint modes as the adjoint of the
  selected program (`modeSelect_disabled`, `modeSelect_adjoint`, `batX_disabled`).
-/

open Matrix

namespace Graded

namespace Algo

namespace X

open Upper Batch Level

/-! ### The label width at the boundaries -/

/-- At the precision `2^m − 3` there are `P = 2^m` programs. -/
lemma kOf_pow_sub_three {m : ℕ} (hm : 2 ≤ m) : kOf (2 ^ m - 3) + 1 = m := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [kOf_succ, show 2 ^ m - 3 + 3 = 2 ^ m by omega, Nat.clog_pow 2 m (by norm_num)]

/-- At the precision `2^m − 2` there are `P = 2^{m+1}` programs. -/
lemma kOf_pow_sub_two {m : ℕ} (hm : 2 ≤ m) : kOf (2 ^ m - 2) + 1 = m + 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [kOf_succ, show 2 ^ m - 2 + 3 = 2 ^ m + 1 by omega]
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num), pow_succ]
    omega
  · exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)

lemma two_le_two_qOf (N : ℕ) : 2 ≤ 2 * qOf N := by
  have : 4095 ≤ qOf N := le_max_left _ _
  omega

/-! ### The tree at depths zero and one -/

section General

variable {R : Type} [Fintype R] [DecidableEq R] {α : Type} (t0 : ℕ → ℕ)
  (leaf : (L : ℕ) → (Bits (Fin L) → α) → Circ (PS L R ⊕ Fin (t0 L)))

omit [Fintype R] [DecidableEq R] in
/-- At depth zero the tree is its leaf. -/
lemma bsel_heq_zero {J L : ℕ} (F : Bits (Fin L) → α) (hJ : J = 0) :
    HEq (bsel t0 leaf J L F) (leaf L F) := by
  subst hJ
  rfl

omit [Fintype R] [DecidableEq R] in
/-- **At depth one the tree is the doubled selection of two leaves**, the second reading the
programs `xs (2^{l+1} + progIdx y)` (the address identity). -/
lemma bsel_heq_one (xs : ℕ → α) {J k l : ℕ} (hJ : J = 1) (hk : k = l + 1) :
    HEq (bsel t0 leaf J (k + 1) fun y => xs (Block.progIdx y))
      ((dbl (leaf (l + 1) fun y => xs (Block.progIdx y))
        (leaf (l + 1) fun y => xs (2 ^ (l + 1) + Block.progIdx y))).map
          (Sum.map id finSumFinEquiv)) := by
  subst hJ hk
  apply heq_of_eq
  have e₀ : (fun y : Bits (Fin (l + 1)) =>
      xs (Block.progIdx (k := l + 1) (Fin.snoc (α := fun _ => Bool) y false))) =
      fun y => xs (Block.progIdx y) := by
    funext y
    rw [progIdx_snoc]
    simp
  have e₁ : (fun y : Bits (Fin (l + 1)) =>
      xs (Block.progIdx (k := l + 1) (Fin.snoc (α := fun _ => Bool) y true))) =
      fun y => xs (2 ^ (l + 1) + Block.progIdx y) := by
    funext y
    rw [progIdx_snoc]
    simp only [if_true]
    congr 1
    omega
  rw [bsel_succ, bsel_zero, bsel_zero, e₀, e₁]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- The counts of the tree at depth one: the two leaves, `8` Toffolis and `12` operations. -/
lemma bsel_counts_one (xs : ℕ → α) {J k l : ℕ} (hJ : J = 1) (hk : k = l + 1) :
    (bsel t0 leaf J (k + 1) fun y => xs (Block.progIdx y)).tofCount =
      (leaf (l + 1) fun y => xs (Block.progIdx y)).tofCount +
        (leaf (l + 1) fun y => xs (2 ^ (l + 1) + Block.progIdx y)).tofCount + 8 ∧
    (bsel t0 leaf J (k + 1) fun y => xs (Block.progIdx y)).opCount =
      (leaf (l + 1) fun y => xs (Block.progIdx y)).opCount +
        (leaf (l + 1) fun y => xs (2 ^ (l + 1) + Block.progIdx y)).opCount + 12 := by
  subst hJ hk
  have e₀ : (fun y : Bits (Fin (l + 1)) =>
      xs (Block.progIdx (k := l + 1) (Fin.snoc (α := fun _ => Bool) y false))) =
      fun y => xs (Block.progIdx y) := by
    funext y
    rw [progIdx_snoc]
    simp
  have e₁ : (fun y : Bits (Fin (l + 1)) =>
      xs (Block.progIdx (k := l + 1) (Fin.snoc (α := fun _ => Bool) y true))) =
      fun y => xs (2 ^ (l + 1) + Block.progIdx y) := by
    funext y
    rw [progIdx_snoc]
    simp only [if_true]
    congr 1
    omega
  rw [tofCount_bsel_succ, opCount_bsel_succ, bsel_zero, bsel_zero, e₀, e₁]
  exact ⟨rfl, rfl⟩

end General

/-! ### One group: `p = d² − 3` -/

/-- **One group at `p = d² − 3`**: batch width `2 q`, depth zero, the temporaries of one
selection circuit. -/
theorem params_oneGroup (N : ℕ) :
    bOf N (2 ^ (2 * qOf N) - 3) = 2 * qOf N ∧ jOf N (2 ^ (2 * qOf N) - 3) = 0 ∧
      tBat N (2 ^ (2 * qOf N) - 3) = t0X N (2 * qOf N) := by
  have hk := kOf_pow_sub_three (two_le_two_qOf N)
  have hb : bOf N (2 ^ (2 * qOf N) - 3) = 2 * qOf N := by unfold bOf; omega
  have hj : jOf N (2 ^ (2 * qOf N) - 3) = 0 := by unfold jOf; omega
  refine ⟨hb, hj, ?_⟩
  rw [tBat_eq, hb, hj, Nat.mul_zero, Nat.zero_add]

/-- **At `p = d² − 3` the batched circuit is the circuit of the compiler of Theorem 2.2.** -/
theorem batX_oneGroup (N : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    HEq (batX N (2 ^ (2 * qOf N) - 3) xs) (selX N (2 ^ (2 * qOf N) - 3) xs) := by
  exact bsel_heq_zero (t0X N) (selL N) _ (params_oneGroup N).2.1

/-! ### Two groups: `p = d² − 2` -/

/-- **Two groups at `p = d² − 2`**: batch width `2 q`, depth one, the temporaries of one
selection circuit and two masked mode bits, shared by the two batches. -/
theorem params_twoGroups (N : ℕ) :
    bOf N (2 ^ (2 * qOf N) - 2) = 2 * qOf N ∧ jOf N (2 ^ (2 * qOf N) - 2) = 1 ∧
      tBat N (2 ^ (2 * qOf N) - 2) = 2 + t0X N (2 * qOf N) := by
  have hk := kOf_pow_sub_two (two_le_two_qOf N)
  have hb : bOf N (2 ^ (2 * qOf N) - 2) = 2 * qOf N := by unfold bOf; omega
  have hj : jOf N (2 ^ (2 * qOf N) - 2) = 1 := by unfold jOf; omega
  refine ⟨hb, hj, ?_⟩
  rw [tBat_eq, hb, hj]

/-- **At `p = d² − 2` the batched circuit is the doubled selection of two batches**: the
selection circuits of the programs `xs (progIdx y)` and `xs (d² + progIdx y)` on the label width
`2 q = l + 1`, the second batch selected by the top label bit, with shared temporaries. -/
theorem batX_twoGroups (N : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    HEq (batX N (2 ^ (2 * qOf N) - 2) xs)
      ((dbl (selL N (2 * qOf N - 1 + 1) fun y => xs (Block.progIdx y))
        (selL N (2 * qOf N - 1 + 1) fun y => xs (2 ^ (2 * qOf N - 1 + 1) + Block.progIdx y))).map
          (Sum.map id finSumFinEquiv)) := by
  have hk := kOf_pow_sub_two (two_le_two_qOf N)
  have hq := two_le_two_qOf N
  have hk2 : kOf (2 ^ (2 * qOf N) - 2) = 2 * qOf N - 1 + 1 := by omega
  exact bsel_heq_one (t0X N) (selL N) xs (params_twoGroups N).2.1 hk2

/-- **The counts at `p = d² − 2`**: the two batches and the `8` Toffolis and `12` operations of
the doubled selection. -/
theorem counts_twoGroups (N : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    (batX N (2 ^ (2 * qOf N) - 2) xs).tofCount =
      (selL N (2 * qOf N - 1 + 1) fun y => xs (Block.progIdx y)).tofCount +
        (selL N (2 * qOf N - 1 + 1) fun y =>
          xs (2 ^ (2 * qOf N - 1 + 1) + Block.progIdx y)).tofCount + 8 ∧
    (batX N (2 ^ (2 * qOf N) - 2) xs).opCount =
      (selL N (2 * qOf N - 1 + 1) fun y => xs (Block.progIdx y)).opCount +
        (selL N (2 * qOf N - 1 + 1) fun y =>
          xs (2 ^ (2 * qOf N - 1 + 1) + Block.progIdx y)).opCount + 12 := by
  have hk := kOf_pow_sub_two (two_le_two_qOf N)
  have hq := two_le_two_qOf N
  have hk2 : kOf (2 ^ (2 * qOf N) - 2) = 2 * qOf N - 1 + 1 := by omega
  exact bsel_counts_one (t0X N) (selL N) xs (params_twoGroups N).2.1 hk2

/-! ### A larger tree -/

/-- **A larger tree at `p = 2^{2q + j} − 3`**: batch width `2 q`, depth `j`, the `2^j` batches
sharing the `2 j + t₀` temporaries. -/
theorem params_tree (N j : ℕ) :
    bOf N (2 ^ (2 * qOf N + j) - 3) = 2 * qOf N ∧ jOf N (2 ^ (2 * qOf N + j) - 3) = j ∧
      tBat N (2 ^ (2 * qOf N + j) - 3) = 2 * j + t0X N (2 * qOf N) := by
  have hk := kOf_pow_sub_three (m := 2 * qOf N + j) (by have := two_le_two_qOf N; omega)
  have hb : bOf N (2 ^ (2 * qOf N + j) - 3) = 2 * qOf N := by unfold bOf; omega
  have hj : jOf N (2 ^ (2 * qOf N + j) - 3) = j := by unfold jOf; omega
  refine ⟨hb, hj, ?_⟩
  rw [tBat_eq, hb, hj]

/-! ### Disabled and adjoint modes -/

section Modes

variable {L : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- **On the disabled mode `(0,0)` the coherent selection acts as the identity**, for every
label. -/
theorem modeSelect_disabled (W : Bits (Fin L) → Op R) (a b : Bits (PS L R))
    (ha : a ∘ Sum.inl = fun _ => false) :
    modeSelect W a b = (1 : Op (PS L R)) a b := by
  rw [modeSelect_apply]
  have hm : modeOp (W ((a ∘ Sum.inr) ∘ Sum.inl)) (a ∘ Sum.inl) = 1 := by
    rw [ha]
    simp [modeOp]
  rw [hm, Matrix.one_apply, Matrix.one_apply]
  by_cases h : a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos h]
    have e : a = b ↔ (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr := by
      rw [fun_sum_eq_iff a b, fun_sum_eq_iff (a ∘ Sum.inr) (b ∘ Sum.inr)]
      exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩
    by_cases h' : (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr
    · rw [if_pos h', if_pos (e.2 h')]
    · rw [if_neg h', if_neg (fun hab => h' (e.1 hab))]
  · rw [if_neg h, if_neg]
    rintro rfl
    exact h ⟨rfl, rfl⟩

/-- **On the adjoint modes the coherent selection acts as the adjoint of the selected
program.** -/
theorem modeSelect_adjoint (W : Bits (Fin L) → Op R) (a b : Bits (PS L R))
    (ha : a ∘ Sum.inl = ![false, true]) (hab : a ∘ Sum.inl = b ∘ Sum.inl)
    (hl : (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl) :
    modeSelect W a b =
      (W ((a ∘ Sum.inr) ∘ Sum.inl))ᴴ ((a ∘ Sum.inr) ∘ Sum.inr) ((b ∘ Sum.inr) ∘ Sum.inr) := by
  rw [modeSelect_apply, if_pos ⟨hab, hl⟩, ha]
  simp [modeOp]

end Modes

/-- **The batched circuit is the identity on the disabled mode `(0,0)`**: for every precision and
every batch of every group, the circuit implements a coherent selection whose entries on this mode
are those of the identity. -/
theorem batX_disabled (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    Implements (batX N p xs) (cleanEmb (SelW KX N p) (Fin (tBat N p)))
        (modeSelect (L := kOf p + 1) fun y => KX.unit (xs (Block.progIdx y))) ∧
      ∀ a b : Bits (SelW KX N p), a ∘ Sum.inl = (fun _ => false) →
        modeSelect (L := kOf p + 1) (fun y => KX.unit (xs (Block.progIdx y))) a b =
          (1 : Op (SelW KX N p)) a b :=
  ⟨(batX_spec N p xs).2, fun a b ha => modeSelect_disabled _ a b ha⟩

end X

end Algo

end Graded
