import GradedSynthesis.Endpoint.Results

/-!
# Theorem 2.2: one Las Vegas procedure by restarts (Section 8)

The compiler `compile N p M m` of Section 8 caps every search loop at `m` rounds and returns
nothing with probability at most `B 2^{−m}`, `B = P (nodes + 1)` (`compile_fail`). Here the cap is
fixed once and for all at `m⋆ = 1 + ⌈log₂ B⌉` (`capStar`), so that one capped run fails with
probability at most `1/2` (`compile_capStar_fail`), and the Las Vegas procedure restarts this
same capped run, with fresh coins, until it returns. No limit over caps is involved.

**Restarts of a trial** `trial : Rnd (Option α)`.

* `lvTrunc S trial emit r`: **the truncation after `r` trials**. The setup `S` is charged once,
  then at most `r` trials are run, each charged one extra unit of loop overhead, stopped at the
  first success `a`, whose emission `emit a` is charged before `some a` is returned. It is
  `Rnd.retry` with the acceptance `Option.isSome`, the nested option flattened (`lvLoop`).
* **One procedure** (`lvLoop_succ_right`, `lvTrunc_succ`): the truncation after `r + 1` trials
  runs the truncation after `r` trials and continues, with one more trial, only on failure. A
  path succeeding within `r` trials is therefore a path of every later truncation, with the same
  output and the same cost (`runBits_lvTrunc_mono`).
* `prob_lvTrunc_none`: if one trial fails with probability at most `1/2`, the truncation after
  `r` trials fails with probability at most `2^{−r}`. `ecost_lvTrunc_le`: its expected cost is at
  most `S + 2 (E[cost of a trial] + 1) + E` for **every** `r`, when every emission costs at most
  `E`; cost and success may be correlated within a trial, and no independence other than that of
  the restarts is used. `outs_lvTrunc`: every output is an output of one trial.

**Bit-stream semantics.**

* `runBits x ω`: the run of `x` on the bit list `ω`: the coins read the bits in order and the
  charges are added; the result is the output, the cost and the unread bits, or `none` when the
  bits run out. `depth x`: the maximal number of coins on a path. A run reads a prefix of `ω`
  and is unchanged by appending bits (`runBits_append`, `runBits_prefix`).
* `ex_eq_avg`, `ecost_eq_avg`, `prob_eq_card`: for `n ≥ depth x`, the expectation, the expected
  cost and the probabilities are uniform averages over the `2^n` bit strings of length `n`.
* `lvRunBits S trial emit ω`: **the unbounded procedure**: trials on consecutive segments of `ω`
  until one succeeds. Its successes are exactly those of the truncations
  (`lvRunBits_eq_some_iff`); it stops at a finite prefix of `ω`, independently of the later bits
  (`lvRunBits_append`, `lvRunBits_stop`, `lvRunBits_prefix_free`); it succeeds on all but a
  fraction at most `2^{−r}` of the bit strings of length `n ≥ r · depth trial`
  (`lvRunBits_success`); and on uniform bit strings of any length the expected cost of its runs
  stopping within the bits obeys the same bound as the truncations (`lvRunBits_ecost_le`).

**The compiler** (Theorem 2.2).

* `lvCompile N p M r`: the truncation after `r` trials of the restarts of `compile N p M m⋆`;
  `lvCompileBits`: the unbounded procedure on a bit stream (`lvCompileBits_success`,
  `lvCompileBits_ecost`).
* `LasVegasSpec`: Theorem 2.2 for one procedure given by its truncations: expected bit cost
  polynomial in `N + p + |M|` uniformly in the number `r` of trials, failure probability at most
  `2^{−r}`, soundness of every returned description, and consistency of the truncations.
* `lasVegasSpec_of_select`, `lasVegasSpec_lvCompile`: **`lvCompile` satisfies `LasVegasSpec`**
  (from `compile_of_select`, `compile_fail` and `compile_ecost_poly`); `lvCompile_tendsto`: it
  returns almost surely.

**Regression.** A toy trial reading one coin: repeated failure, then success
(`lvToy_runBits_two`, `lvToy_lvRunBits`), and the failure probabilities and expected costs of
the truncations after `0, 1, 2` trials.
-/

open Filter
open scoped Matrix.Norms.L2Operator
open scoped BigOperators

namespace Graded

namespace Algo

namespace Rnd

variable {α β : Type}

/-! ### Trees -/

lemma bind_ret_right : ∀ x : Rnd α, bind x ret = x
  | ret _ => rfl
  | coin k => by
    simp only [bind]
    congr 1
    funext b
    exact bind_ret_right (k b)
  | tick c r => by
    simp only [bind]
    rw [bind_ret_right r]

@[simp] lemma bind_tick (c : ℕ) (x : Rnd α) (f : α → Rnd β) :
    bind (tick c x) f = tick c (bind x f) := rfl

@[simp] lemma bind_coin (k : Bool → Rnd α) (f : α → Rnd β) :
    bind (coin k) f = coin fun b => bind (k b) f := rfl

lemma prob_tick (c : ℕ) (x : Rnd α) (P : α → Prop) : prob (tick c x) P = prob x P := rfl

/-! ### Bit-stream semantics -/

/-- **The run on a bit stream**: the coins read the bits of `ω` in order and the charges are
added. The result is the output, the cost and the unread bits, or `none` when the bits run
out. -/
def runBits : Rnd α → List Bool → Option (α × ℕ × List Bool)
  | ret a, ω => some (a, 0, ω)
  | coin _, [] => none
  | coin k, b :: ω => runBits (k b) ω
  | tick c x, ω => (runBits x ω).map fun y => (y.1, c + y.2.1, y.2.2)

/-- **The depth**: the maximal number of coins on a path. -/
def depth : Rnd α → ℕ
  | ret _ => 0
  | coin k => max (depth (k true)) (depth (k false)) + 1
  | tick _ x => depth x

@[simp] lemma runBits_ret (a : α) (ω : List Bool) : runBits (ret a) ω = some (a, 0, ω) := rfl
@[simp] lemma runBits_coin_nil (k : Bool → Rnd α) : runBits (coin k) [] = none := rfl
@[simp] lemma runBits_coin_cons (k : Bool → Rnd α) (b : Bool) (ω : List Bool) :
    runBits (coin k) (b :: ω) = runBits (k b) ω := rfl
@[simp] lemma runBits_tick (c : ℕ) (x : Rnd α) (ω : List Bool) :
    runBits (tick c x) ω = (runBits x ω).map fun y => (y.1, c + y.2.1, y.2.2) := rfl

@[simp] lemma depth_ret (a : α) : depth (ret a) = 0 := rfl
@[simp] lemma depth_coin (k : Bool → Rnd α) :
    depth (coin k) = max (depth (k true)) (depth (k false)) + 1 := rfl
@[simp] lemma depth_tick (c : ℕ) (x : Rnd α) : depth (tick c x) = depth x := rfl

/-- **The run of a sequential composition**: the second part reads the bits left by the first,
and the costs add. -/
lemma runBits_bind : ∀ (x : Rnd α) (f : α → Rnd β) (ω : List Bool),
    runBits (bind x f) ω = (runBits x ω).bind fun y =>
      (runBits (f y.1) y.2.2).map fun z => (z.1, y.2.1 + z.2.1, z.2.2)
  | ret a, f, ω => by
    simp only [bind_ret, runBits_ret, Option.bind_some, zero_add]
    cases runBits (f a) ω <;> rfl
  | coin k, f, [] => rfl
  | coin k, f, b :: ω => by
    simp only [bind_coin, runBits_coin_cons]
    exact runBits_bind (k b) f ω
  | tick c x, f, ω => by
    simp only [bind_tick, runBits_tick]
    rw [runBits_bind x f ω]
    cases runBits x ω with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Option.bind_some, Option.map_map]
      cases runBits (f y.1) y.2.2 with
      | none => rfl
      | some z => simp [add_assoc]

/-- **A run reads a prefix**: appending bits changes neither the output nor the cost. -/
lemma runBits_append : ∀ (x : Rnd α) {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool}
    (ω' : List Bool), runBits x ω = some (a, c, rest) →
      runBits x (ω ++ ω') = some (a, c, rest ++ ω')
  | ret a', ω, a, c, rest, ω', h => by
    simp only [runBits_ret, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | coin k, [], a, c, rest, ω', h => by simp at h
  | coin k, b :: ω, a, c, rest, ω', h => by
    simp only [runBits_coin_cons] at h
    simp only [List.cons_append, runBits_coin_cons]
    exact runBits_append (k b) ω' h
  | tick c' x, ω, a, c, rest, ω', h => by
    simp only [runBits_tick] at h ⊢
    cases hx : runBits x ω with
    | none => rw [hx] at h; simp at h
    | some y =>
      obtain ⟨a₁, c₁, rest₁⟩ := y
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [runBits_append x ω' hx]
      rfl

/-- The unread bits are a suffix of the bits. -/
lemma runBits_suffix : ∀ (x : Rnd α) {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool},
    runBits x ω = some (a, c, rest) → rest <:+ ω
  | ret a', ω, a, c, rest, h => by
    simp only [runBits_ret, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact List.suffix_refl _
  | coin k, [], a, c, rest, h => by simp at h
  | coin k, b :: ω, a, c, rest, h => by
    simp only [runBits_coin_cons] at h
    exact (runBits_suffix (k b) h).trans (List.suffix_cons b ω)
  | tick c' x, ω, a, c, rest, h => by
    simp only [runBits_tick] at h
    cases hx : runBits x ω with
    | none => rw [hx] at h; simp at h
    | some y =>
      obtain ⟨a₁, c₁, rest₁⟩ := y
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact runBits_suffix x hx

/-- **The read prefix alone gives the same run**, with no bits left. -/
lemma runBits_prefix : ∀ (x : Rnd α) {pre rest : List Bool} {a : α} {c : ℕ},
    runBits x (pre ++ rest) = some (a, c, rest) → runBits x pre = some (a, c, [])
  | ret a', pre, rest, a, c, h => by
    simp only [runBits_ret, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have hpre : pre = [] := by simpa using h
    subst hpre
    rfl
  | coin k, [], rest, a, c, h => by
    exfalso
    cases rest with
    | nil => simp at h
    | cons b rest' =>
      simp only [List.nil_append, runBits_coin_cons] at h
      have := (runBits_suffix (k b) h).length_le
      simp at this
  | coin k, b :: pre, rest, a, c, h => by
    simp only [List.cons_append, runBits_coin_cons] at h ⊢
    exact runBits_prefix (k b) h
  | tick c' x, pre, rest, a, c, h => by
    simp only [runBits_tick] at h ⊢
    cases hx : runBits x (pre ++ rest) with
    | none => rw [hx] at h; simp at h
    | some y =>
      obtain ⟨a₁, c₁, rest₁⟩ := y
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [runBits_prefix x hx]
      rfl

/-- The output of a run is a possible output. -/
lemma outs_of_runBits : ∀ (x : Rnd α) {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool},
    runBits x ω = some (a, c, rest) → Outs x a
  | ret a', ω, a, c, rest, h => by
    simp only [runBits_ret, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    rfl
  | coin k, [], a, c, rest, h => by simp at h
  | coin k, b :: ω, a, c, rest, h => by
    simp only [runBits_coin_cons] at h
    cases b
    · exact Or.inr (outs_of_runBits (k false) h)
    · exact Or.inl (outs_of_runBits (k true) h)
  | tick c' x, ω, a, c, rest, h => by
    simp only [runBits_tick] at h
    cases hx : runBits x ω with
    | none => rw [hx] at h; simp at h
    | some y =>
      obtain ⟨a₁, c₁, rest₁⟩ := y
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact outs_of_runBits x hx

/-- At least `depth x` bits suffice for a run. -/
lemma runBits_isSome : ∀ (x : Rnd α) (ω : List Bool), depth x ≤ ω.length → (runBits x ω).isSome
  | ret a, ω, _ => rfl
  | coin k, [], h => by simp at h
  | coin k, b :: ω, h => by
    simp only [runBits_coin_cons]
    simp only [depth_coin, List.length_cons] at h
    exact runBits_isSome (k b) ω (by cases b <;> omega)
  | tick c x, ω, h => by
    simp only [runBits_tick, Option.isSome_map]
    exact runBits_isSome x ω h

/-- `f` at the output of the run on `ω`, and `0` when the bits run out. -/
def runVal (x : Rnd α) (f : α → ℝ) (ω : List Bool) : ℝ :=
  ((runBits x ω).map fun y => f y.1).getD 0

/-- The cost of the run on `ω`, and `0` when the bits run out. -/
def runCost (x : Rnd α) (ω : List Bool) : ℕ :=
  ((runBits x ω).map fun y => y.2.1).getD 0

lemma card_univ_bits (n : ℕ) : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

/-- **The expectation is a uniform average over bit strings** of any length `n ≥ depth x`. -/
theorem ex_eq_avg : ∀ (x : Rnd α) (f : α → ℝ) {n : ℕ}, depth x ≤ n →
    ex x f = (∑ ω : Fin n → Bool, runVal x f (List.ofFn ω)) / 2 ^ n
  | ret a, f, n, _ => by
    simp only [ex_ret, runVal, runBits_ret, Option.map_some, Option.getD_some]
    rw [Finset.sum_const, nsmul_eq_mul, card_univ_bits]
    field_simp
  | coin k, f, n, h => by
    simp only [depth_coin] at h
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_fin_succ_fun n, Fintype.sum_bool]
    simp only [List.ofFn_cons]
    have e : ∀ (b : Bool) (ω : List Bool), runVal (coin k) f (b :: ω) = runVal (k b) f ω :=
      fun _ _ => rfl
    simp only [e]
    rw [ex_coin, ex_eq_avg (k true) f (n := n) (by omega),
      ex_eq_avg (k false) f (n := n) (by omega), pow_succ]
    field_simp
  | tick c x, f, n, h => by
    rw [ex_tick, ex_eq_avg x f h]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [runVal, runBits_tick, Option.map_map]
    rfl

/-- **The expected cost is a uniform average over bit strings** of any length `n ≥ depth x`. -/
theorem ecost_eq_avg : ∀ (x : Rnd α) {n : ℕ}, depth x ≤ n →
    ecost x = (∑ ω : Fin n → Bool, (runCost x (List.ofFn ω) : ℝ)) / 2 ^ n
  | ret a, n, _ => by simp [runCost]
  | coin k, n, h => by
    simp only [depth_coin] at h
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_fin_succ_fun n, Fintype.sum_bool]
    simp only [List.ofFn_cons]
    have e : ∀ (b : Bool) (ω : List Bool), runCost (coin k) (b :: ω) = runCost (k b) ω :=
      fun _ _ => rfl
    simp only [e]
    rw [ecost_coin, ecost_eq_avg (k true) (n := n) (by omega),
      ecost_eq_avg (k false) (n := n) (by omega), pow_succ]
    field_simp
  | tick c x, n, h => by
    rw [ecost_tick, ecost_eq_avg x h]
    have e : ∀ ω : Fin n → Bool,
        (runCost (tick c x) (List.ofFn ω) : ℝ) = c + runCost x (List.ofFn ω) := by
      intro ω
      have hs := runBits_isSome x (List.ofFn ω) (by rw [List.length_ofFn]; exact h)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
      simp [runCost, hy]
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_univ_bits]
    field_simp

/-- **A probability is the fraction of bit strings** of any length `n ≥ depth x` on which the
run returns an output satisfying `P`. -/
theorem prob_eq_card (x : Rnd α) (P : α → Prop) [DecidablePred P] {n : ℕ} (hn : depth x ≤ n) :
    prob x P = ((Finset.univ.filter fun ω : Fin n → Bool =>
      ∃ y ∈ runBits x (List.ofFn ω), P y.1).card : ℝ) / 2 ^ n := by
  rw [prob_eq, ex_eq_avg x _ hn, Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  unfold runVal
  cases runBits x (List.ofFn ω) with
  | none => simp
  | some y => by_cases hP : P y.1 <;> simp [hP]

lemma depth_bind_le : ∀ (x : Rnd α) (f : α → Rnd β) {D : ℕ}, (∀ a, depth (f a) ≤ D) →
    depth (bind x f) ≤ depth x + D
  | ret a, f, D, h => by simpa using h a
  | coin k, f, D, h => by
    simp only [bind_coin, depth_coin]
    have h1 := depth_bind_le (k true) f h
    have h2 := depth_bind_le (k false) f h
    omega
  | tick c x, f, D, h => by
    simp only [bind_tick, depth_tick]
    exact depth_bind_le x f h

/-! ### Restarts of a trial -/

/-- Keep a success; on failure continue with `k`. -/
def lvCont (k : Rnd (Option α)) : Option α → Rnd (Option α)
  | some a => ret (some a)
  | none => k

/-- Charge the emission cost `emit a` of a success `a`. -/
def lvEmit (emit : α → ℕ) : Option α → Rnd (Option α)
  | some a => tick (emit a) (ret (some a))
  | none => ret none

/-- **At most `r` trials**, each charged one unit of loop overhead, stopped at the first success:
the restarts `Rnd.retry` with the acceptance `Option.isSome`, the nested option flattened. -/
def lvLoop (trial : Rnd (Option α)) (r : ℕ) : Rnd (Option α) :=
  bind (retry (tick 1 trial) Option.isSome r) fun o => ret o.join

/-- **The truncation after `r` trials of the Las Vegas procedure**: charge the setup `S` once,
then run at most `r` trials, each charged one extra unit of loop overhead, stopped at the first
success `a`; on success charge the emission cost `emit a` and return `some a`. -/
def lvTrunc (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (r : ℕ) : Rnd (Option α) :=
  tick S (bind (lvLoop trial r) (lvEmit emit))

@[simp] lemma lvCont_some (k : Rnd (Option α)) (a : α) : lvCont k (some a) = ret (some a) := rfl
@[simp] lemma lvCont_none (k : Rnd (Option α)) : lvCont k none = k := rfl
@[simp] lemma lvEmit_some (emit : α → ℕ) (a : α) :
    lvEmit emit (some a) = tick (emit a) (ret (some a)) := rfl
@[simp] lemma lvEmit_none (emit : α → ℕ) : lvEmit emit none = ret none := rfl

lemma lvLoop_zero (trial : Rnd (Option α)) : lvLoop trial 0 = ret none := rfl

lemma lvTrunc_zero (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) :
    lvTrunc S trial emit 0 = tick S (ret none) := rfl

/-- One trial, then at most `r` more on failure. -/
lemma lvLoop_succ (trial : Rnd (Option α)) (r : ℕ) :
    lvLoop trial (r + 1) = bind (tick 1 trial) (lvCont (lvLoop trial r)) := by
  unfold lvLoop
  simp only [retry]
  rw [bind_assoc]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some a => rfl

/-- `r + s` trials are `r` trials followed, on failure, by `s` trials. -/
lemma lvLoop_add (trial : Rnd (Option α)) (r s : ℕ) :
    lvLoop trial (r + s) = bind (lvLoop trial r) (lvCont (lvLoop trial s)) := by
  induction r with
  | zero => rw [Nat.zero_add, lvLoop_zero]; rfl
  | succ r ih =>
    rw [show r + 1 + s = (r + s) + 1 by omega, lvLoop_succ, lvLoop_succ, ih, bind_assoc]
    congr 1
    funext o
    cases o <;> rfl

lemma lvLoop_one (trial : Rnd (Option α)) : lvLoop trial 1 = tick 1 trial := by
  rw [lvLoop_succ, lvLoop_zero]
  have e : lvCont (ret none : Rnd (Option α)) = ret := by
    funext o
    cases o <;> rfl
  rw [e, bind_ret_right]

/-- **One procedure**: `r + 1` trials run the first `r` trials and continue, with one more trial,
only on failure. -/
theorem lvLoop_succ_right (trial : Rnd (Option α)) (r : ℕ) :
    lvLoop trial (r + 1) = bind (lvLoop trial r) (lvCont (lvLoop trial 1)) :=
  lvLoop_add trial r 1

/-- **One procedure**: the truncation after `r + 1` trials runs the truncation after `r` trials
and continues only on failure, with one more trial (its overhead, its cost and its emission). -/
theorem lvTrunc_succ (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (r : ℕ) :
    lvTrunc S trial emit (r + 1) =
      bind (lvTrunc S trial emit r) (lvCont (tick 1 (bind trial (lvEmit emit)))) := by
  unfold lvTrunc
  rw [lvLoop_succ_right, lvLoop_one, bind_assoc, bind_tick, bind_assoc]
  congr 2
  funext o
  cases o <;> rfl

lemma runBits_bind_lvCont {x : Rnd (Option α)} (k : Rnd (Option α)) {ω : List Bool} {a : α}
    {c : ℕ} {rest : List Bool} (h : runBits x ω = some (some a, c, rest)) :
    runBits (bind x (lvCont k)) ω = some (some a, c, rest) := by
  rw [runBits_bind, h]
  simp

/-- A family of truncations, each continuing the previous one only on failure, keeps every
successful path, with its output and its cost. -/
lemma runBits_mono_of_succ {x : ℕ → Rnd (Option α)} {k : Rnd (Option α)}
    (hx : ∀ r, x (r + 1) = bind (x r) (lvCont k)) {r r' : ℕ} (hr : r ≤ r') {ω : List Bool}
    {a : α} {c : ℕ} {rest : List Bool} (h : runBits (x r) ω = some (some a, c, rest)) :
    runBits (x r') ω = some (some a, c, rest) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← Nat.add_assoc, hx]
    exact runBits_bind_lvCont k (ih (Nat.le_add_right r d))

/-- **Every path succeeding within `r` trials is a path of every later truncation**, with the
same output and the same cost. -/
theorem runBits_lvTrunc_mono (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) {r r' : ℕ}
    (hr : r ≤ r') {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool}
    (h : runBits (lvTrunc S trial emit r) ω = some (some a, c, rest)) :
    runBits (lvTrunc S trial emit r') ω = some (some a, c, rest) :=
  runBits_mono_of_succ (lvTrunc_succ S trial emit) hr h

lemma depth_lvLoop_le (trial : Rnd (Option α)) :
    ∀ r : ℕ, depth (lvLoop trial r) ≤ r * depth trial
  | 0 => by simp [lvLoop_zero]
  | r + 1 => by
    rw [lvLoop_succ]
    refine (depth_bind_le _ _ (D := r * depth trial) fun o => ?_).trans ?_
    · cases o with
      | some a => simp
      | none => exact depth_lvLoop_le trial r
    · rw [depth_tick, Nat.succ_mul]
      omega

/-- The truncation after `r` trials reads at most `r · depth trial` bits. -/
lemma depth_lvTrunc_le (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (r : ℕ) :
    depth (lvTrunc S trial emit r) ≤ r * depth trial := by
  unfold lvTrunc
  rw [depth_tick]
  refine (depth_bind_le _ _ (D := 0) fun o => ?_).trans ?_
  · cases o <;> simp
  · simpa using depth_lvLoop_le trial r

/-! ### Failure probability, expected cost and outputs of the truncations -/

lemma prob_tick_isSome (trial : Rnd (Option α))
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) :
    prob (tick 1 trial) (fun b => b.isSome = false) ≤ 1 / 2 := by
  rw [prob_tick]
  refine le_trans (le_of_eq ?_) htrial
  congr 1
  funext b
  cases b <;> simp

lemma outs_lvLoop (trial : Rnd (Option α)) (r : ℕ) {a : α}
    (h : Outs (lvLoop trial r) (some a)) : Outs trial (some a) := by
  unfold lvLoop at h
  rw [outs_bind] at h
  obtain ⟨o, ho, h2⟩ := h
  rw [outs_ret] at h2
  cases o with
  | none => simp at h2
  | some b =>
    simp only [Option.join_some] at h2
    subst h2
    exact (outs_retry_some _ _ r _ ho).1

/-- **Every output of a truncation is an output of one trial.** -/
theorem outs_lvTrunc (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (r : ℕ) {a : α}
    (h : Outs (lvTrunc S trial emit r) (some a)) : Outs trial (some a) := by
  unfold lvTrunc at h
  rw [outs_tick, outs_bind] at h
  obtain ⟨o, ho, h2⟩ := h
  cases o with
  | none => simp at h2
  | some b =>
    simp at h2
    subst h2
    exact outs_lvLoop trial r ho

lemma prob_lvLoop_none (trial : Rnd (Option α)) (r : ℕ) :
    prob (lvLoop trial r) (fun o => o = none) =
      prob (retry (tick 1 trial) Option.isSome r) (fun o => o = none) := by
  classical
  unfold lvLoop
  rw [prob_bind, prob_eq]
  refine ex_congr _ fun o ho => ?_
  rw [prob_eq, ex_ret]
  cases o with
  | none => simp
  | some b =>
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (outs_retry_some _ _ r b ho).2
    simp

/-- **The truncation after `r` trials fails with probability at most `2^{−r}`** when one trial
fails with probability at most `1/2`. -/
theorem prob_lvTrunc_none (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ)
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) (r : ℕ) :
    prob (lvTrunc S trial emit r) (fun o => o = none) ≤ (1 / 2) ^ r := by
  classical
  unfold lvTrunc
  rw [prob_tick, prob_bind]
  have e : ex (lvLoop trial r) (fun o => prob (lvEmit emit o) (fun o' => o' = none)) =
      prob (lvLoop trial r) (fun o => o = none) := by
    rw [prob_eq]
    refine ex_congr _ fun o _ => ?_
    rw [prob_eq]
    cases o <;> simp
  rw [e, prob_lvLoop_none]
  exact prob_retry_none _ _ (prob_tick_isSome trial htrial) r

/-- **The expected cost of the truncation after `r` trials is at most
`S + 2 (E[cost of a trial] + 1) + E`, for every `r`**, when one trial fails with probability at
most `1/2` and every emission costs at most `E`. Cost and success may be correlated within a
trial. -/
theorem ecost_lvTrunc_le (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ)
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) {E : ℕ}
    (hE : ∀ a, Outs trial (some a) → emit a ≤ E) (r : ℕ) :
    ecost (lvTrunc S trial emit r) ≤ S + 2 * (ecost trial + 1) + E := by
  unfold lvTrunc
  rw [ecost_tick, ecost_bind]
  have h1 : ecost (lvLoop trial r) ≤ 2 * (ecost trial + 1) := by
    unfold lvLoop
    rw [ecost_bind]
    simp only [ecost_ret, ex_const, add_zero]
    have := ecost_retry _ _ (prob_tick_isSome trial htrial) r
    rw [ecost_tick] at this
    push_cast at this
    linarith
  have h2 : ex (lvLoop trial r) (fun o => ecost (lvEmit emit o)) ≤ E := by
    refine ex_le_of_outs _ fun o ho => ?_
    cases o with
    | none => simp
    | some a =>
      simp only [lvEmit_some, ecost_tick, ecost_ret, add_zero]
      exact_mod_cast hE a (outs_lvLoop trial r ho)
  linarith

/-! ### The unbounded procedure on a bit stream -/

/-- **The restarts on a bit stream**: trials on consecutive segments of `ω` until one succeeds,
each charged one unit of loop overhead; `none` when the bits run out. A failed trial that reads
no bit leaves the same bits to every later trial, which then fail as well: the procedure then
never succeeds and returns `none`. -/
def lvRunLoop (trial : Rnd (Option α)) (ω : List Bool) : Option (α × ℕ × List Bool) :=
  match runBits trial ω with
  | none => none
  | some (some a, c, rest) => some (a, 1 + c, rest)
  | some (none, c, rest) =>
    if rest.length < ω.length then
      (lvRunLoop trial rest).map fun y => (y.1, (1 + c) + y.2.1, y.2.2)
    else none
termination_by ω.length

/-- **The unbounded Las Vegas procedure on a bit stream**: the setup `S`, then trials on
consecutive segments of `ω` until one succeeds, then the emission. The result is the output,
the total cost and the unread bits, or `none` when the bits run out. -/
def lvRunBits (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (ω : List Bool) :
    Option (α × ℕ × List Bool) :=
  (lvRunLoop trial ω).map fun y => (y.1, S + (y.2.1 + emit y.1), y.2.2)

theorem lvRunLoop_append (trial : Rnd (Option α)) (ω' ω : List Bool) {a : α} {c : ℕ}
    {rest : List Bool} (h : lvRunLoop trial ω = some (a, c, rest)) :
    lvRunLoop trial (ω ++ ω') = some (a, c, rest ++ ω') := by
  rw [lvRunLoop] at h
  rw [lvRunLoop]
  cases hx : runBits trial ω with
  | none => rw [hx] at h; simp at h
  | some y =>
    obtain ⟨o, c₁, rest₁⟩ := y
    rw [runBits_append trial ω' hx]
    rw [hx] at h
    cases o with
    | some a' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩
    | none =>
      simp only at h ⊢
      by_cases hlt : rest₁.length < ω.length
      · rw [if_pos hlt] at h
        have hlt' : (rest₁ ++ ω').length < (ω ++ ω').length := by
          simp only [List.length_append]; omega
        rw [if_pos hlt']
        obtain ⟨⟨a₂, c₂, rest₂⟩, hy, hy'⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hy'
        obtain ⟨rfl, rfl, rfl⟩ := hy'
        rw [lvRunLoop_append trial ω' rest₁ hy]
        rfl
      · rw [if_neg hlt] at h
        simp at h
termination_by ω.length

theorem lvRunLoop_of_lvLoop (trial : Rnd (Option α)) :
    ∀ (r : ℕ) {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool},
      runBits (lvLoop trial r) ω = some (some a, c, rest) → lvRunLoop trial ω = some (a, c, rest)
  | 0, ω, a, c, rest, h => by simp [lvLoop_zero] at h
  | r + 1, ω, a, c, rest, h => by
    rw [lvLoop_succ, runBits_bind, runBits_tick] at h
    rw [lvRunLoop]
    cases hx : runBits trial ω with
    | none => rw [hx] at h; simp at h
    | some y =>
      obtain ⟨o, c₁, rest₁⟩ := y
      rw [hx] at h
      simp only [Option.map_some, Option.bind_some] at h
      cases o with
      | some a' =>
        simp only [lvCont_some, runBits_ret, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          add_zero] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none =>
        simp only [lvCont_none] at h
        obtain ⟨⟨o₂, c₂, rest₂⟩, hz, hz'⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hz'
        obtain ⟨rfl, rfl, rfl⟩ := hz'
        have ih := lvRunLoop_of_lvLoop trial r hz
        simp only
        by_cases hlt : rest₁.length < ω.length
        · rw [if_pos hlt, ih]
          rfl
        · exfalso
          have hsuf := runBits_suffix trial hx
          have heq : rest₁ = ω :=
            hsuf.eq_of_length (le_antisymm hsuf.length_le (not_lt.1 hlt))
          subst heq
          rw [lvRunLoop, hx] at ih
          simp at ih

/-- A success of the restarts on `ω` is a success of at most `|ω| + 1` trials: every failed trial
reads at least one bit. -/
theorem lvLoop_of_lvRunLoop (trial : Rnd (Option α)) (ω : List Bool) {a : α} {c : ℕ}
    {rest : List Bool} (h : lvRunLoop trial ω = some (a, c, rest)) :
    ∃ r, r ≤ ω.length + 1 ∧ runBits (lvLoop trial r) ω = some (some a, c, rest) := by
  rw [lvRunLoop] at h
  cases hx : runBits trial ω with
  | none => rw [hx] at h; simp at h
  | some y =>
    obtain ⟨o, c₁, rest₁⟩ := y
    rw [hx] at h
    cases o with
    | some a' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨1, by omega, ?_⟩
      rw [lvLoop_succ, runBits_bind, runBits_tick, hx]
      simp
    | none =>
      simp only at h
      by_cases hlt : rest₁.length < ω.length
      · rw [if_pos hlt] at h
        obtain ⟨⟨a₂, c₂, rest₂⟩, hy, hy'⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at hy'
        obtain ⟨rfl, rfl, rfl⟩ := hy'
        obtain ⟨r, hr, hrun⟩ := lvLoop_of_lvRunLoop trial rest₁ hy
        refine ⟨r + 1, by omega, ?_⟩
        rw [lvLoop_succ, runBits_bind, runBits_tick, hx]
        simp [hrun]
      · rw [if_neg hlt] at h
        simp at h
termination_by ω.length

theorem lvRunBits_of_lvTrunc (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (r : ℕ)
    {ω : List Bool} {a : α} {c : ℕ} {rest : List Bool}
    (h : runBits (lvTrunc S trial emit r) ω = some (some a, c, rest)) :
    lvRunBits S trial emit ω = some (a, c, rest) := by
  unfold lvTrunc at h
  rw [runBits_tick, runBits_bind] at h
  cases hx : runBits (lvLoop trial r) ω with
  | none => rw [hx] at h; simp at h
  | some y =>
    obtain ⟨o, c₁, rest₁⟩ := y
    rw [hx] at h
    cases o with
    | none => simp at h
    | some a' =>
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold lvRunBits
      rw [lvRunLoop_of_lvLoop trial r hx]
      rfl

theorem lvTrunc_of_lvRunBits (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) {ω : List Bool}
    {a : α} {c : ℕ} {rest : List Bool} (h : lvRunBits S trial emit ω = some (a, c, rest)) :
    ∃ r, r ≤ ω.length + 1 ∧ runBits (lvTrunc S trial emit r) ω = some (some a, c, rest) := by
  unfold lvRunBits at h
  obtain ⟨⟨a₁, c₁, rest₁⟩, hy, hy'⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hy'
  obtain ⟨rfl, rfl, rfl⟩ := hy'
  obtain ⟨r, hr, hrun⟩ := lvLoop_of_lvRunLoop trial ω hy
  refine ⟨r, hr, ?_⟩
  unfold lvTrunc
  rw [runBits_tick, runBits_bind, hrun]
  simp

/-- **The unbounded procedure returns exactly the successes of the truncations**, with the same
cost and the same unread bits. -/
theorem lvRunBits_eq_some_iff (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) {ω : List Bool}
    {a : α} {c : ℕ} {rest : List Bool} :
    lvRunBits S trial emit ω = some (a, c, rest) ↔
      ∃ r, runBits (lvTrunc S trial emit r) ω = some (some a, c, rest) :=
  ⟨fun h => (lvTrunc_of_lvRunBits S trial emit h).imp fun _ h => h.2,
    fun ⟨r, h⟩ => lvRunBits_of_lvTrunc S trial emit r h⟩

/-- **The procedure stops at a finite prefix**: on every extension `ω ++ ω'` of a bit list on
which it succeeds, it returns the same output at the same cost and leaves `rest ++ ω'`. -/
theorem lvRunBits_append (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (ω' ω : List Bool)
    {a : α} {c : ℕ} {rest : List Bool} (h : lvRunBits S trial emit ω = some (a, c, rest)) :
    lvRunBits S trial emit (ω ++ ω') = some (a, c, rest ++ ω') := by
  unfold lvRunBits at h ⊢
  obtain ⟨⟨a₁, c₁, rest₁⟩, hy, hy'⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at hy'
  obtain ⟨rfl, rfl, rfl⟩ := hy'
  rw [lvRunLoop_append trial ω' ω hy]
  rfl

/-- **The stopping prefix**: a success on `ω` is a success on the prefix of the read bits, with
no bits left. -/
theorem lvRunBits_stop (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) {ω : List Bool} {a : α}
    {c : ℕ} {rest : List Bool} (h : lvRunBits S trial emit ω = some (a, c, rest)) :
    ∃ pre, ω = pre ++ rest ∧ lvRunBits S trial emit pre = some (a, c, []) := by
  obtain ⟨r, -, hr⟩ := lvTrunc_of_lvRunBits S trial emit h
  obtain ⟨pre, rfl⟩ := runBits_suffix _ hr
  exact ⟨pre, rfl, lvRunBits_of_lvTrunc S trial emit r (runBits_prefix _ hr)⟩

/-- **The stopping prefixes are prefix-free**: no proper extension of a stopping prefix is a
stopping prefix. -/
theorem lvRunBits_prefix_free (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ)
    {ω ω' : List Bool} {a a' : α} {c c' : ℕ} (h : lvRunBits S trial emit ω = some (a, c, []))
    (h' : lvRunBits S trial emit (ω ++ ω') = some (a', c', [])) : ω' = [] := by
  have e := lvRunBits_append S trial emit ω' ω h
  rw [h'] at e
  simp only [List.nil_append, Option.some.injEq, Prod.mk.injEq] at e
  exact e.2.2.symm

/-- **Almost-sure termination**: if one trial fails with probability at most `1/2`, the
unbounded procedure succeeds on all but a fraction at most `2^{−r}` of the bit strings of any
length `n ≥ r · depth trial`. -/
theorem lvRunBits_success (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ)
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) {r n : ℕ} (hn : r * depth trial ≤ n) :
    1 - (1 / 2) ^ r ≤ ((Finset.univ.filter fun ω : Fin n → Bool =>
      (lvRunBits S trial emit (List.ofFn ω)).isSome).card : ℝ) / 2 ^ n := by
  set T := lvTrunc S trial emit r with hT
  have hd : depth T ≤ n := (depth_lvTrunc_le S trial emit r).trans hn
  have hP := prob_eq_card T (fun o => o.isSome = true) hd
  have h1 : prob T (fun o => o = none) ≤ (1 / 2) ^ r := prob_lvTrunc_none S trial emit htrial r
  have h3 : prob T (fun o => o = none ∨ o.isSome = true) = 1 := by
    classical
    rw [prob_eq, ex_congr T (g := fun _ => 1) fun o _ => by cases o <;> simp, ex_const]
  have h2 := prob_or_le T (fun o => o = none) (fun o => o.isSome = true)
  have h4 : (Finset.univ.filter fun ω : Fin n → Bool =>
      ∃ y ∈ runBits T (List.ofFn ω), y.1.isSome = true) ⊆
      Finset.univ.filter fun ω : Fin n → Bool => (lvRunBits S trial emit (List.ofFn ω)).isSome := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    obtain ⟨⟨o, c, rest⟩, hy, hs⟩ := hω
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 hs
    rw [lvRunBits_of_lvTrunc S trial emit r (Option.mem_def.1 hy)]
    rfl
  have h5 : ((Finset.univ.filter fun ω : Fin n → Bool =>
      ∃ y ∈ runBits T (List.ofFn ω), y.1.isSome = true).card : ℝ) ≤
      ((Finset.univ.filter fun ω : Fin n → Bool =>
        (lvRunBits S trial emit (List.ofFn ω)).isSome).card : ℝ) := by
    exact_mod_cast Finset.card_le_card h4
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [hP] at h2
  calc 1 - (1 / 2) ^ r ≤ ((Finset.univ.filter fun ω : Fin n → Bool =>
        ∃ y ∈ runBits T (List.ofFn ω), y.1.isSome = true).card : ℝ) / 2 ^ n := by linarith
    _ ≤ _ := by gcongr

/-- The cost of the unbounded procedure on `ω`, and `0` when it does not stop within `ω`. -/
def lvRunCost (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ) (ω : List Bool) : ℕ :=
  ((lvRunBits S trial emit ω).map fun y => y.2.1).getD 0

/-- **The expected cost of the unbounded procedure**: on uniform bit strings of any length `n`,
the expected cost of the runs stopping within the `n` bits is at most
`S + 2 (E[cost of a trial] + 1) + E`. As `n → ∞` these expectations increase to the expected cost
of the procedure, which stops almost surely (`lvRunBits_success`). -/
theorem lvRunBits_ecost_le (S : ℕ) (trial : Rnd (Option α)) (emit : α → ℕ)
    (htrial : prob trial (fun o => o = none) ≤ 1 / 2) {E : ℕ}
    (hE : ∀ a, Outs trial (some a) → emit a ≤ E) (n : ℕ) :
    (∑ ω : Fin n → Bool, (lvRunCost S trial emit (List.ofFn ω) : ℝ)) / 2 ^ n ≤
      S + 2 * (ecost trial + 1) + E := by
  have hd : depth (lvTrunc S trial emit (n + 1)) ≤ n + (n + 1) * depth trial :=
    (depth_lvTrunc_le S trial emit (n + 1)).trans (Nat.le_add_left _ _)
  have hcost := ecost_lvTrunc_le S trial emit htrial hE (n + 1)
  rw [ecost_eq_avg _ hd, ← (Fin.appendEquiv n ((n + 1) * depth trial)).sum_comp,
    Fintype.sum_prod_type] at hcost
  have key : ∀ (ω : Fin n → Bool) (ω' : Fin ((n + 1) * depth trial) → Bool),
      (lvRunCost S trial emit (List.ofFn ω) : ℝ) ≤
        runCost (lvTrunc S trial emit (n + 1))
          (List.ofFn (Fin.appendEquiv n ((n + 1) * depth trial) (ω, ω'))) := by
    intro ω ω'
    have e : (Fin.appendEquiv n ((n + 1) * depth trial) (ω, ω') :
        Fin (n + (n + 1) * depth trial) → Bool) = Fin.append ω ω' := rfl
    rw [e, List.ofFn_fin_append]
    unfold lvRunCost
    cases hω : lvRunBits S trial emit (List.ofFn ω) with
    | none => simp
    | some y =>
      obtain ⟨a, c, rest⟩ := y
      obtain ⟨r, hr, hrun⟩ := lvTrunc_of_lvRunBits S trial emit hω
      rw [List.length_ofFn] at hr
      have h1 := runBits_lvTrunc_mono S trial emit hr hrun
      have h2 := runBits_append _ (List.ofFn ω') h1
      simp [runCost, h2]
  have hsum : (2 : ℝ) ^ ((n + 1) * depth trial) *
      ∑ ω : Fin n → Bool, (lvRunCost S trial emit (List.ofFn ω) : ℝ) ≤
      ∑ ω : Fin n → Bool, ∑ ω' : Fin ((n + 1) * depth trial) → Bool,
        (runCost (lvTrunc S trial emit (n + 1))
          (List.ofFn (Fin.appendEquiv n ((n + 1) * depth trial) (ω, ω'))) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    calc (2 : ℝ) ^ ((n + 1) * depth trial) * (lvRunCost S trial emit (List.ofFn ω) : ℝ)
        = ∑ _ω' : Fin ((n + 1) * depth trial) → Bool,
            (lvRunCost S trial emit (List.ofFn ω) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_univ_bits]
      _ ≤ _ := Finset.sum_le_sum fun ω' _ => key ω ω'
  have h2 : (0 : ℝ) < 2 ^ ((n + 1) * depth trial) := by positivity
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  calc (∑ ω : Fin n → Bool, (lvRunCost S trial emit (List.ofFn ω) : ℝ)) / 2 ^ n
      = (2 ^ ((n + 1) * depth trial) *
          ∑ ω : Fin n → Bool, (lvRunCost S trial emit (List.ofFn ω) : ℝ)) /
          2 ^ (n + (n + 1) * depth trial) := by
        rw [pow_add]
        field_simp
    _ ≤ _ := by gcongr
    _ ≤ _ := hcost

/-! ### Regression: a trial failing on its first coin and succeeding on the second -/

/-- A toy trial reading one coin: `true` returns `7`, `false` fails. -/
def lvToyTrial : Rnd (Option ℕ) := coin fun b => if b then ret (some 7) else ret none

/-- The truncations of the restarts of the toy trial, with setup `5` and emission `2`. -/
def lvToy (r : ℕ) : Rnd (Option ℕ) := lvTrunc 5 lvToyTrial (fun _ => 2) r

lemma lvToy_depth : depth lvToyTrial = 1 ∧ depth (lvToy 2) = 2 := ⟨rfl, rfl⟩

/-- No trial: only the setup is charged and no bit is read. -/
theorem lvToy_runBits_zero : runBits (lvToy 0) [false, true] = some (none, 5, [false, true]) :=
  rfl

/-- One trial: it reads `false` and fails. -/
theorem lvToy_runBits_one : runBits (lvToy 1) [false, true] = some (none, 6, [true]) := rfl

/-- **Failure, then success**: the first trial reads `false` and fails, the second reads `true`
and returns `7`, at cost `5 + 1 + 1 + 2`. -/
theorem lvToy_runBits_two : runBits (lvToy 2) [false, true] = some (some 7, 9, []) := by decide

/-- Later truncations keep the successful path, and appended bits are left unread. -/
theorem lvToy_runBits_three :
    runBits (lvToy 3) [false, true, false] = some (some 7, 9, [false]) := by decide

/-- **Repeated failure, then success**, for the unbounded procedure. -/
theorem lvToy_lvRunBits :
    lvRunBits 5 lvToyTrial (fun _ => 2) [false, false, true, false] = some (7, 10, [false]) :=
  lvRunBits_of_lvTrunc 5 lvToyTrial (fun _ => 2) 3 (by decide)

/-- The bits run out before a success. -/
theorem lvToy_lvRunBits_none : lvRunBits 5 lvToyTrial (fun _ => 2) [false, false] = none := by
  simp [lvRunBits, lvRunLoop, lvToyTrial]

theorem lvToy_prob_zero : prob (lvToy 0) (fun o => o = none) = 1 := by
  rw [prob_eq]
  simp [lvToy, lvTrunc, lvLoop, retry]

theorem lvToy_prob_one : prob (lvToy 1) (fun o => o = none) = 1 / 2 := by
  rw [prob_eq]
  simp [lvToy, lvTrunc, lvLoop, retry, lvToyTrial]

theorem lvToy_prob_two : prob (lvToy 2) (fun o => o = none) = 1 / 4 := by
  rw [prob_eq]
  simp [lvToy, lvTrunc, lvLoop, retry, lvToyTrial]
  norm_num

/-- The same probability as the fraction of the bit strings of length `2` on which the run
fails. -/
theorem lvToy_prob_two_bits : prob (lvToy 2) (fun o => o = none) = 1 / 4 := by
  rw [prob_eq_card _ _ (n := 2) (by decide)]
  rw [show (Finset.univ.filter fun ω : Fin 2 → Bool =>
      ∃ y ∈ runBits (lvToy 2) (List.ofFn ω), y.1 = none).card = 1 by decide]
  norm_num

theorem lvToy_ecost_zero : ecost (lvToy 0) = 5 := by
  simp [lvToy, lvTrunc, lvLoop, retry]

theorem lvToy_ecost_one : ecost (lvToy 1) = 7 := by
  simp [lvToy, lvTrunc, lvLoop, retry, lvToyTrial]
  norm_num

theorem lvToy_ecost_two : ecost (lvToy 2) = 8 := by
  simp [lvToy, lvTrunc, lvLoop, retry, lvToyTrial]
  norm_num

end Rnd

/-! ### The Las Vegas compiler -/

/-- **The cap of one run**: `m⋆ = 1 + ⌈log₂ B⌉`, where `B = P (nodes + 1)` is the factor of the
failure bound `B 2^{−m}` of `compile_fail` (`P = 2^{k+1}` stages). -/
def capStar (N p : ℕ) : ℕ :=
  1 + Nat.clog 2 (2 ^ (Upper.kOf p + 1) * (nodes (Fintype.card (Fin (Upper.qOf N)))
    (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1) + 1))

lemma mul_half_pow_clog_le (B : ℕ) : (B : ℝ) * (1 / 2) ^ (1 + Nat.clog 2 B) ≤ 1 / 2 := by
  have hle : (B : ℝ) ≤ 2 ^ Nat.clog 2 B := by exact_mod_cast Nat.le_pow_clog (by norm_num) B
  have e : (2 : ℝ) ^ Nat.clog 2 B * (1 / 2) ^ (1 + Nat.clog 2 B) = 1 / 2 := by
    rw [pow_add, pow_one, mul_left_comm, ← mul_pow]
    norm_num
  calc (B : ℝ) * (1 / 2) ^ (1 + Nat.clog 2 B)
      ≤ 2 ^ Nat.clog 2 B * (1 / 2) ^ (1 + Nat.clog 2 B) := by gcongr
    _ = 1 / 2 := e

/-- **One run capped at `m⋆` fails with probability at most `1/2`.** -/
theorem compile_capStar_fail {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Rnd.prob (compile N p M (capStar N p)) (fun o => o = none) ≤ 1 / 2 := by
  refine (compile_fail M hU₀ hM (capStar N p)).trans (le_of_eq_of_le ?_ (mul_half_pow_clog_le
    (2 ^ (Upper.kOf p + 1) * (nodes (Fintype.card (Fin (Upper.qOf N)))
      (Depth.kk (Fintype.card (Fin (Upper.qOf N))) + 1) + 1))))
  rw [capStar]
  push_cast
  ring

/-- **The Las Vegas compiler**, truncated after `r` trials: restarts of the run
`compile N p M m⋆` capped at `m⋆ = capStar N p`, with fresh coins, until one returns. The
setup and emission charges are `0`: every trial charges the public setup itself. -/
noncomputable def lvCompile (N p : ℕ) (M : InMat N) (r : ℕ) : Rnd (Option (Out N)) :=
  Rnd.lvTrunc 0 (compile N p M (capStar N p)) (fun _ => 0) r

/-- **A Las Vegas procedure given by its truncations**: for the dimension `N`, the precision
`p`, the input `M` and every number `r` of trials, the truncation after `r` trials. -/
abbrev LvAlg : Type := ∀ N : ℕ, ℕ → InMat N → ℕ → Rnd (Option (Out N))

/-- **Theorem 2.2 for one Las Vegas procedure** `alg`, indexed by the number `r` of trials: there
are constants `C, C_w` and an exponent `k` such that, for every input satisfying the promise
`‖M − U₀‖ ≤ 2^{−p−6}`:

1. the expected bit cost, failed trials included, is at most `C (N + p + |M| + 2)^k`, one bound
   for every `r`;
2. the truncation after `r` trials returns nothing with probability at most `2^{−r}`;
3. every returned description is sound (`Sound`);
4. the truncations form one procedure: the truncation after `r + 1` trials runs the truncation
   after `r` trials and continues, with a fixed continuation `K`, only on failure. -/
def LasVegasSpec (alg : LvAlg) : Prop :=
  ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
    ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
    ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      (∀ r : ℕ, Rnd.ecost (alg N p M r) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
      (∀ r : ℕ, Rnd.prob (alg N p M r) (fun o => o = none) ≤ (1 / 2) ^ r) ∧
      (∀ (r : ℕ) (o : Out N), Rnd.Outs (alg N p M r) (some o) → Sound KW Cw p M.val U₀ o) ∧
      ∃ K : Rnd (Option (Out N)), ∀ r : ℕ,
        alg N p M (r + 1) = Rnd.bind (alg N p M r) (Rnd.lvCont K)

/-- The restart bound `2 (E[cost of one capped run] + 1)` is at most
`4 c_N^{350} (N + p + |M| + 2)^{420}`. -/
lemma compile_capStar_ecost {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    2 * (Rnd.ecost (compile N p M (capStar N p)) + 1) ≤
      4 * (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have h2 := compile_ecost_poly M hN hp hU₀ hM (capStar N p)
  have hX : (1 : ℝ) ≤ ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N + p + M.size + 2))
  have hc : (1 : ℝ) ≤ (cN : ℝ) ^ 350 :=
    one_le_pow₀ (by exact_mod_cast (by have := sixteen_le_cN; omega : 1 ≤ cN))
  have h3 : (1 : ℝ) ≤ (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by nlinarith
  linarith

/-- **The expected bit cost of the Las Vegas compiler is at most
`4 c_N^{350} (N + p + |M| + 2)^{420}`** for every number of trials, `c_N = 2^{4095}`. -/
theorem lvCompile_ecost {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (r : ℕ) :
    Rnd.ecost (lvCompile N p M r) ≤
      4 * (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have h1 := Rnd.ecost_lvTrunc_le 0 (compile N p M (capStar N p)) (fun _ => 0)
    (compile_capStar_fail M hU₀ hM) (E := 0) (fun _ _ => le_rfl) r
  have h2 := compile_capStar_ecost M hN hp hU₀ hM
  unfold lvCompile
  push_cast at h1
  linarith

/-- **The Las Vegas compiler fails within `r` trials with probability at most `2^{−r}`.** -/
theorem lvCompile_fail {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    (r : ℕ) : Rnd.prob (lvCompile N p M r) (fun o => o = none) ≤ (1 / 2) ^ r :=
  Rnd.prob_lvTrunc_none _ _ _ (compile_capStar_fail M hU₀ hM) r

/-- Every description returned by the Las Vegas compiler is returned by one capped run. -/
theorem outs_lvCompile {N p : ℕ} {M : InMat N} {r : ℕ} {o : Out N}
    (h : Rnd.Outs (lvCompile N p M r) (some o)) :
    Rnd.Outs (compile N p M (capStar N p)) (some o) :=
  Rnd.outs_lvTrunc _ _ _ r h

/-- **One procedure**: the truncation after `r + 1` trials of the Las Vegas compiler runs the
truncation after `r` trials and, only on failure, one more capped run. -/
theorem lvCompile_succ (N p : ℕ) (M : InMat N) (r : ℕ) :
    lvCompile N p M (r + 1) = Rnd.bind (lvCompile N p M r)
      (Rnd.lvCont (Rnd.tick 1 (Rnd.bind (compile N p M (capStar N p))
        (Rnd.lvEmit fun _ => 0)))) :=
  Rnd.lvTrunc_succ _ _ _ r

/-- **The Las Vegas compiler satisfies `LasVegasSpec`**, with `C = 4 c_N^{350}` and `k = 420`,
given the selection of Proposition 3.1(ii) for the core of the family (A4), which is used for the
circuit of the returned descriptions and not by the classical algorithm. -/
theorem lasVegasSpec_of_select (Csel : ℝ) (hsel : Round.SelectWith KW Csel) :
    LasVegasSpec lvCompile := by
  obtain ⟨_, Cw, _, _, hCw, hspec⟩ := compile_of_select Csel hsel
  refine ⟨4 * (cN : ℝ) ^ 350, Cw, 420, by have := sixteen_le_cN; positivity, hCw, ?_⟩
  intro N p M hN hp U₀ hU₀ hM
  exact ⟨fun r => lvCompile_ecost M hN hp hU₀ hM r, fun r => lvCompile_fail M hU₀ hM r,
    fun r o ho => (hspec N p M hN hp U₀ hU₀ hM).2.2 _ o (outs_lvCompile ho),
    ⟨_, lvCompile_succ N p M⟩⟩

/-- **Theorem 2.2: the Las Vegas compiler `lvCompile` satisfies `LasVegasSpec`**: one procedure,
restarting the run capped at `m⋆` until it returns, with expected bit cost at most
`4 c_N^{350} (N + p + |M| + 2)^{420}` uniformly in the number of trials, failure probability at
most `2^{−r}` after `r` trials, and only sound descriptions returned. -/
theorem lasVegasSpec_lvCompile : LasVegasSpec lvCompile := by
  obtain ⟨Csel, h⟩ := selectWith_walsh
  exact lasVegasSpec_of_select Csel h

/-- **Almost-sure return**: under `LasVegasSpec`, the probability that the truncation after `r`
trials returns nothing tends to zero. -/
theorem LasVegasSpec.tendsto_fail {alg : LvAlg} (h : LasVegasSpec alg) {N p : ℕ} (M : InMat N)
    (hN : 2 ≤ N) (hp : 1 ≤ p) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Tendsto (fun r => Rnd.prob (alg N p M r) (fun o => o = none)) atTop (nhds 0) := by
  obtain ⟨C, Cw, k, -, -, h⟩ := h
  refine squeeze_zero (fun r => Rnd.prob_nonneg _ _) (h N p M hN hp U₀ hU₀ hM).2.1 ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Under `LasVegasSpec`, every path succeeding within `r` trials is a path of every later
truncation, with the same output and the same cost. -/
theorem LasVegasSpec.runBits_mono {alg : LvAlg} (h : LasVegasSpec alg) {N p : ℕ} (M : InMat N)
    (hN : 2 ≤ N) (hp : 1 ≤ p) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    {r r' : ℕ} (hr : r ≤ r') {ω : List Bool} {o : Out N} {c : ℕ} {rest : List Bool}
    (hrun : Rnd.runBits (alg N p M r) ω = some (some o, c, rest)) :
    Rnd.runBits (alg N p M r') ω = some (some o, c, rest) := by
  obtain ⟨C, Cw, k, -, -, h⟩ := h
  obtain ⟨K, hK⟩ := (h N p M hN hp U₀ hU₀ hM).2.2.2
  exact Rnd.runBits_mono_of_succ hK hr hrun

/-- **The Las Vegas compiler returns almost surely.** -/
theorem lvCompile_tendsto {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    Tendsto (fun r => Rnd.prob (lvCompile N p M r) (fun o => o = none)) atTop (nhds 0) :=
  lasVegasSpec_lvCompile.tendsto_fail M hN hp hU₀ hM

/-- **The Las Vegas compiler on a bit stream**: capped runs of `compile N p M m⋆` on
consecutive segments of `ω` until one returns; the result is the description, the total bit
cost and the unread bits, or `none` when the bits run out. -/
noncomputable def lvCompileBits (N p : ℕ) (M : InMat N) (ω : List Bool) :
    Option (Out N × ℕ × List Bool) :=
  Rnd.lvRunBits 0 (compile N p M (capStar N p)) (fun _ => 0) ω

/-- The successes of the compiler on a bit stream are exactly those of its truncations. -/
theorem lvCompileBits_eq_some_iff {N p : ℕ} {M : InMat N} {ω : List Bool} {o : Out N} {c : ℕ}
    {rest : List Bool} :
    lvCompileBits N p M ω = some (o, c, rest) ↔
      ∃ r, Rnd.runBits (lvCompile N p M r) ω = some (some o, c, rest) :=
  Rnd.lvRunBits_eq_some_iff _ _ _

/-- **Almost-sure termination of the compiler on a bit stream**: it returns on all but a
fraction at most `2^{−r}` of the bit strings of any length `n ≥ r · depth`, where `depth` is the
maximal number of coins of one capped run. -/
theorem lvCompileBits_success {N p : ℕ} (M : InMat N) {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ) (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6))
    {r n : ℕ} (hn : r * Rnd.depth (compile N p M (capStar N p)) ≤ n) :
    1 - (1 / 2) ^ r ≤ ((Finset.univ.filter fun ω : Fin n → Bool =>
      (lvCompileBits N p M (List.ofFn ω)).isSome).card : ℝ) / 2 ^ n :=
  Rnd.lvRunBits_success _ _ _ (compile_capStar_fail M hU₀ hM) hn

/-- **The expected bit cost of the compiler on a bit stream**: on uniform bit strings of any
length `n`, the expected cost of the runs returning within the `n` bits is at most
`4 c_N^{350} (N + p + |M| + 2)^{420}`. -/
theorem lvCompileBits_ecost {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (n : ℕ) :
    (∑ ω : Fin n → Bool,
        ((((lvCompileBits N p M (List.ofFn ω)).map fun y => y.2.1).getD 0 : ℕ) : ℝ)) / 2 ^ n ≤
      4 * (cN : ℝ) ^ 350 * ((N + p + M.size + 2 : ℕ) : ℝ) ^ 420 := by
  have h1 := Rnd.lvRunBits_ecost_le 0 (compile N p M (capStar N p)) (fun _ => 0)
    (compile_capStar_fail M hU₀ hM) (E := 0) (fun _ _ => le_rfl) n
  have h2 := compile_capStar_ecost M hN hp hU₀ hM
  push_cast at h1
  exact h1.trans (by linarith)

/-- Every description returned by the compiler on a bit stream is returned by one capped run. -/
theorem lvCompileBits_outs {N p : ℕ} {M : InMat N} {ω : List Bool} {o : Out N} {c : ℕ}
    {rest : List Bool} (h : lvCompileBits N p M ω = some (o, c, rest)) :
    Rnd.Outs (compile N p M (capStar N p)) (some o) := by
  obtain ⟨r, hr⟩ := lvCompileBits_eq_some_iff.1 h
  exact outs_lvCompile (Rnd.outs_of_runBits _ hr)

end Algo

end Graded
