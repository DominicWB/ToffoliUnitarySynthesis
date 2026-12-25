import GradedSynthesis.Micro.SLP
import GradedSynthesis.Micro.Bits

/-!
# Generic straight-line builders

All builders place their gates at an offset `n` (the index of their first gate) and read only
signals below `n` or their own earlier gates. Their specifications are stated for any valuation
`V` satisfying `ConsC V n gates`.

* `iterB` — iterate a step builder, threading the offset and a state of signal indices;
* `muxB` — `if s then a else b` (three gates, one `AND`);
* `cmpB` — comparison of a register with a constant (`ltF`);
* `shB` — barrel shifter `u ↦ u >>> S` for a binary shift amount `S`.
-/

namespace Graded

namespace Micro

namespace SLP

/-! ### Iteration -/

/-- Iterate a step builder `st i n s` (step index, offset, state). -/
def iterB {σ : Type*} (st : ℕ → ℕ → σ → List G × σ) (n : ℕ) (s₀ : σ) : ℕ → List G × σ
  | 0 => ([], s₀)
  | m + 1 =>
    ((iterB st n s₀ m).1 ++ (st m (n + (iterB st n s₀ m).1.length) (iterB st n s₀ m).2).1,
      (st m (n + (iterB st n s₀ m).1.length) (iterB st n s₀ m).2).2)

/-- Invariant reasoning for `iterB`. -/
theorem iterB_spec {σ : Type*} (st : ℕ → ℕ → σ → List G × σ) (n : ℕ) (s₀ : σ) (V : ℕ → Bool)
    (Inv : ℕ → ℕ → σ → Prop)
    (hstep : ∀ i n' s, Inv i n' s → ConsC V n' (st i n' s).1 →
      Inv (i + 1) (n' + (st i n' s).1.length) (st i n' s).2)
    (h0 : Inv 0 n s₀) :
    ∀ m, ConsC V n (iterB st n s₀ m).1 →
      Inv m (n + (iterB st n s₀ m).1.length) (iterB st n s₀ m).2 := by
  intro m
  induction m with
  | zero => intro _; simpa [iterB] using h0
  | succ m ih =>
    intro h
    simp only [iterB] at h ⊢
    rw [consC_append] at h
    have := hstep m _ _ (ih h.1) h.2
    rw [List.length_append, ← Nat.add_assoc]
    exact this

lemma length_iterB {σ : Type*} (st : ℕ → ℕ → σ → List G × σ) (n : ℕ) (s₀ : σ) (c : ℕ)
    (hc : ∀ i n' s, (st i n' s).1.length = c) : ∀ m, (iterB st n s₀ m).1.length = c * m := by
  intro m
  induction m with
  | zero => simp [iterB]
  | succ m ih => simp only [iterB, List.length_append, ih, hc]; ring

/-! ### Single-gate maps -/

lemma consC_map_range {V : ℕ → Bool} {n : ℕ} (f : ℕ → G) (m : ℕ) :
    ConsC V n ((List.range m).map f) ↔ ∀ i < m, V (n + i) = evq (f i) (n + i) V := by
  constructor
  · intro h i hi
    have := h i (by simpa using hi)
    simpa using this
  · intro h j hj
    have hj' : j < m := by simpa using hj
    simpa using h j hj'

/-! ### Multiplexer -/

/-- `if s then a else b`, output at `n + 2`. -/
def muxB (n s a b : ℕ) : List G := [gXor a b, gAnd s n, gXor b (n + 1)]

@[simp] lemma length_muxB (n s a b : ℕ) : (muxB n s a b).length = 3 := rfl

lemma muxB_spec {V : ℕ → Bool} {n s a b : ℕ} (hs : s < n) (ha : a < n) (hb : b < n)
    (h : ConsC V n (muxB n s a b)) : V (n + 2) = if V s then V a else V b := by
  unfold muxB at h
  rw [consC_cons, consC_cons, consC_singleton] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [evq_gXor V ha hb] at h0
  rw [evq_gAnd V (by omega) (by omega)] at h1
  rw [show n + 1 + 1 = n + 2 by omega, evq_gXor V (by omega) (by omega)] at h2
  rw [h2, h1, h0]
  cases V s <;> cases V a <;> cases V b <;> rfl

/-! ### Comparison with a constant -/

/-- One comparator gate: `lt_{i+1}` from `x_i` and `lt_i` (`lt_0` is the `false` signal `f0`). -/
def cmpGate (n : ℕ) (x : ℕ → ℕ) (C f0 i : ℕ) : G :=
  if C.testBit i then gNOr (x i) (if i = 0 then f0 else n + i - 1)
  else gNAnd (x i) (if i = 0 then f0 else n + i - 1)

/-- The comparator chain: signal `n + i` holds `ltF C (V ∘ x) (i + 1)`. -/
def cmpB (n : ℕ) (x : ℕ → ℕ) (C f0 w : ℕ) : List G :=
  (List.range w).map (cmpGate n x C f0)

/-- Output signal of the comparator. -/
def cmpOut (n f0 w : ℕ) : ℕ := if w = 0 then f0 else n + w - 1

@[simp] lemma length_cmpB (n : ℕ) (x : ℕ → ℕ) (C f0 w : ℕ) : (cmpB n x C f0 w).length = w := by
  simp [cmpB]

lemma evq_cmpGate (V : ℕ → Bool) {n : ℕ} {x : ℕ → ℕ} {C f0 i : ℕ} (hx : x i < n)
    (hf0 : f0 < n) :
    evq (cmpGate n x C f0 i) (n + i) V =
      if C.testBit i then (!V (x i) || V (if i = 0 then f0 else n + i - 1))
      else (!V (x i) && V (if i = 0 then f0 else n + i - 1)) := by
  have hp : (if i = 0 then f0 else n + i - 1) < n + i := by split_ifs <;> omega
  unfold cmpGate
  by_cases hc : C.testBit i = true
  · rw [if_pos hc, if_pos hc]
    exact evq_gNOr V (by omega) hp
  · rw [if_neg hc, if_neg hc]
    exact evq_gNAnd V (by omega) hp

lemma cmpB_spec {V : ℕ → Bool} {n : ℕ} {x : ℕ → ℕ} {C f0 w : ℕ} (hx : ∀ i < w, x i < n)
    (hf0 : f0 < n) (hV0 : V f0 = false) (h : ConsC V n (cmpB n x C f0 w)) :
    V (cmpOut n f0 w) = ltF C (fun i => V (x i)) w := by
  rw [cmpB, consC_map_range] at h
  have key : ∀ i < w, V (n + i) = ltF C (fun i => V (x i)) (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 := h 0 hi
      rw [evq_cmpGate V (hx 0 hi) hf0] at h0
      rw [h0]
      simp [ltF, hV0]
    | succ i ih =>
      intro hi
      have h1 := h (i + 1) hi
      rw [evq_cmpGate V (hx _ hi) hf0] at h1
      rw [h1]
      have hprev : n + (i + 1) - 1 = n + i := by omega
      simp only [show i + 1 ≠ 0 by omega, if_false, hprev, ih (by omega)]
      rfl
  unfold cmpOut
  split_ifs with hw
  · subst hw; simp [ltF, hV0]
  · have := key (w - 1) (by omega)
    rw [show n + (w - 1) = n + w - 1 by omega, show w - 1 + 1 = w by omega] at this
    exact this

lemma cmpB_out_lt {n f0 w : ℕ} (hf0 : f0 < n) : cmpOut n f0 w < n + w := by
  unfold cmpOut; split_ifs <;> omega

/-! ### Barrel shifter -/

/-- One stage: shift the register `inp` (width `w`) down by `sh` if `s` holds. Output bit `i`
at `n + 3 i + 2`. -/
def shStage (n s f0 : ℕ) (inp : ℕ → ℕ) (w sh : ℕ) : List G :=
  (List.range w).flatMap fun i => muxB (n + 3 * i) s (if i + sh < w then inp (i + sh) else f0)
    (inp i)

lemma length_shStage (n s f0 : ℕ) (inp : ℕ → ℕ) (w sh : ℕ) :
    (shStage n s f0 inp w sh).length = 3 * w := by
  unfold shStage
  rw [length_flatMap_range _ (fun i => length_muxB _ _ _ _)]

lemma shStage_spec {V : ℕ → Bool} {n s f0 : ℕ} {inp : ℕ → ℕ} {w sh : ℕ} (hs : s < n)
    (hf0 : f0 < n) (hinp : ∀ i < w, inp i < n) (h : ConsC V n (shStage n s f0 inp w sh)) :
    ∀ i < w, V (n + 3 * i + 2) =
      if V s then (if i + sh < w then V (inp (i + sh)) else V f0) else V (inp i) := by
  intro i hi
  unfold shStage at h
  rw [consC_flatMap_range _ (fun i => length_muxB _ _ _ _)] at h
  have ha : (if i + sh < w then inp (i + sh) else f0) < n + 3 * i := by
    split_ifs with h1
    · exact lt_of_lt_of_le (hinp _ h1) (by omega)
    · omega
  have := muxB_spec (by omega) ha (by have := hinp i hi; omega) (h i hi)
  rw [this]
  split_ifs <;> rfl

/-- The barrel shifter: stage `j` shifts by `2^j` if the shift bit `sx j` is set. -/
def shStep (sx : ℕ → ℕ) (f0 w : ℕ) (j n : ℕ) (reg : ℕ → ℕ) : List G × (ℕ → ℕ) :=
  (shStage n (sx j) f0 reg w (2 ^ j), fun i => n + 3 * i + 2)

def shB (sx : ℕ → ℕ) (f0 w ns n : ℕ) (u : ℕ → ℕ) : List G × (ℕ → ℕ) :=
  iterB (shStep sx f0 w) n u ns

lemma length_shB (sx : ℕ → ℕ) (f0 w ns n : ℕ) (u : ℕ → ℕ) :
    (shB sx f0 w ns n u).1.length = 3 * w * ns := by
  unfold shB
  exact length_iterB _ _ _ _ (fun i n' s => length_shStage _ _ _ _ _ _) ns

/-- **Barrel shifter.** The output register holds the bits of `U >>> S`, where `U` is the value
of the input register and `S` that of the shift register. -/
theorem shB_spec {V : ℕ → Bool} {sx : ℕ → ℕ} {f0 w ns n : ℕ} {u : ℕ → ℕ}
    (hsx : ∀ j < ns, sx j < n) (hf0 : f0 < n) (hV0 : V f0 = false) (hu : ∀ i < w, u i < n)
    (h : ConsC V n (shB sx f0 w ns n u).1) :
    (∀ i < w, (shB sx f0 w ns n u).2 i < n + 3 * w * ns) ∧
    ∀ i < w, V ((shB sx f0 w ns n u).2 i) =
      ((bv w fun i => V (u i)) >>> (bv ns fun j => V (sx j))).testBit i := by
  set U := bv w fun i => V (u i) with hU
  have hUlt : U < 2 ^ w := bv_lt _ _
  let Inv : ℕ → ℕ → (ℕ → ℕ) → Prop := fun j n' reg =>
    (j ≤ ns → (∀ i < w, reg i < n') ∧ n ≤ n' ∧
      ∀ i < w, V (reg i) = U.testBit (i + bv j fun j => V (sx j)))
  have hstep : ∀ j n' reg, Inv j n' reg → ConsC V n' (shStep sx f0 w j n' reg).1 →
      Inv (j + 1) (n' + (shStep sx f0 w j n' reg).1.length) (shStep sx f0 w j n' reg).2 := by
    intro j n' reg hinv hc hj
    obtain ⟨hlt, hn, hval⟩ := hinv (by omega)
    simp only [shStep, length_shStage] at hc ⊢
    refine ⟨fun i hi => by omega, by omega, fun i hi => ?_⟩
    rw [shStage_spec (by have := hsx j (by omega); omega) (by omega) hlt hc i hi, bv_succ]
    cases hb : V (sx j)
    · simp [hval i hi]
    · simp only [if_true, Bool.toNat_true, one_mul]
      split_ifs with hw
      · rw [hval _ hw]; congr 1; ring
      · rw [hV0]
        symm
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le hUlt (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h0 : Inv 0 n u := fun _ => ⟨hu, le_rfl, fun i hi => by simp [bv, hU, testBit_bv, hi]⟩
  have := iterB_spec (shStep sx f0 w) n u V Inv hstep h0 ns h le_rfl
  obtain ⟨hlt, -, hval⟩ := this
  have hlen := length_shB sx f0 w ns n u
  unfold shB at hlen
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := hlt i hi; unfold shB; rw [← hlen]; exact this
  · unfold shB; rw [hval i hi, Nat.testBit_shiftRight, Nat.add_comm]

end SLP

end Micro

end Graded
