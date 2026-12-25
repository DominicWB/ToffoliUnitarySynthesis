import GradedSynthesis.Micro.Step

/-!
# The decoder scan and the per-slot lookup circuit

`scanB` runs `Kb` decoder steps over the body bit signals `xs 0, …, xs (Kb-1)`; `lookB` first
shifts the slot register `u` right by the scale exponent (barrel shifter `shB`) and then scans.
`lookB_spec`: its final signal state encodes the abstract decoder run
`frun B (2^k2) ⟨0, 0, false, rem (U >>> S)⟩ (body bits)`.
-/

namespace Graded

namespace Micro

namespace SLP

/-- One scan step reading body bit `xs i`. -/
def scanStep (B k2 w f0 : ℕ) (xs : ℕ → ℕ) (i n : ℕ) (s : SS) : List G × SS :=
  (stepG B k2 w f0 n s (xs i), stepS B k2 w n s)

/-- The scan over `Kb` body bits. -/
def scanB (B k2 w f0 : ℕ) (xs : ℕ → ℕ) (n : ℕ) (s₀ : SS) (Kb : ℕ) : List G × SS :=
  iterB (scanStep B k2 w f0 xs) n s₀ Kb

lemma length_scanB (B k2 w f0 : ℕ) (xs : ℕ → ℕ) (n : ℕ) (s₀ : SS) (Kb : ℕ) :
    (scanB B k2 w f0 xs n s₀ Kb).1.length = stepLen k2 w * Kb :=
  length_iterB _ _ _ _ (fun _ _ _ => length_stepG _ _ _ _ _ _ _) Kb

/-- The body bits as read by the scan. -/
def bodyBits (V : ℕ → Bool) (xs : ℕ → ℕ) (m : ℕ) : List Bool := (List.range m).map fun i => V (xs i)

theorem scanB_spec {B k2 w f0 : ℕ} {xs : ℕ → ℕ} {n : ℕ} {s₀ : SS} {Kb : ℕ} {st₀ : FS}
    {V : ℕ → Bool} (hxs : ∀ i < Kb, xs i < n) (hf0 : f0 < n) (hV0 : V f0 = false)
    (hb : SSLt B k2 w s₀ n) (henc : Enc B k2 w V s₀ st₀)
    (h : ConsC V n (scanB B k2 w f0 xs n s₀ Kb).1) :
    SSLt B k2 w (scanB B k2 w f0 xs n s₀ Kb).2 (n + stepLen k2 w * Kb) ∧
    Enc B k2 w V (scanB B k2 w f0 xs n s₀ Kb).2 (frun B (2 ^ k2) st₀ (bodyBits V xs Kb)) := by
  let Inv : ℕ → ℕ → SS → Prop := fun i n' s =>
    i ≤ Kb → SSLt B k2 w s n' ∧ n ≤ n' ∧ Enc B k2 w V s (frun B (2 ^ k2) st₀ (bodyBits V xs i))
  have hstep : ∀ i n' s, Inv i n' s → ConsC V n' (scanStep B k2 w f0 xs i n' s).1 →
      Inv (i + 1) (n' + (scanStep B k2 w f0 xs i n' s).1.length)
        (scanStep B k2 w f0 xs i n' s).2 := by
    intro i n' s hinv hc hi
    obtain ⟨hlt, hn, henc'⟩ := hinv (by omega)
    simp only [scanStep, length_stepG] at hc ⊢
    refine ⟨stepS_lt B k2 w n' s hlt, by omega, ?_⟩
    have := stepB_spec (by omega) hV0 (by have := hxs i (by omega); omega) hlt henc' hc
    rw [bodyBits, List.range_succ, List.map_append, frun_append]
    exact this
  have h0 : Inv 0 n s₀ := fun _ => ⟨hb, le_rfl, by simpa [bodyBits, frun_nil] using henc⟩
  have := iterB_spec (scanStep B k2 w f0 xs) n s₀ V Inv hstep h0 Kb h le_rfl
  obtain ⟨hlt, -, henc'⟩ := this
  have hlen := length_scanB B k2 w f0 xs n s₀ Kb
  unfold scanB at hlen ⊢
  rw [hlen] at hlt
  exact ⟨hlt, henc'⟩

/-- The initial decoder state: mode `0` (`t1` is a `true` signal), zero counters, `r` given. -/
def initSS (f0 t1 : ℕ) (r : ℕ → ℕ) : SS where
  m := fun i => if i = 0 then t1 else f0
  p := fun _ => f0
  sg := f0
  r := r
  fd := f0
  ob := fun _ => f0
  os := f0

/-- The per-slot lookup circuit: barrel shift of the slot register, then the scan. -/
def lookB (B k2 w ns Kb f0 t1 : ℕ) (sx xs u : ℕ → ℕ) (n : ℕ) : List G × SS :=
  ((shB sx f0 w ns n u).1 ++
      (scanB B k2 w f0 xs (n + 3 * w * ns) (initSS f0 t1 (shB sx f0 w ns n u).2) Kb).1,
    (scanB B k2 w f0 xs (n + 3 * w * ns) (initSS f0 t1 (shB sx f0 w ns n u).2) Kb).2)

/-- Number of gates of the lookup circuit. -/
def lookLen (k2 w ns Kb : ℕ) : ℕ := 3 * w * ns + stepLen k2 w * Kb

lemma length_lookB (B k2 w ns Kb f0 t1 : ℕ) (sx xs u : ℕ → ℕ) (n : ℕ) :
    (lookB B k2 w ns Kb f0 t1 sx xs u n).1.length = lookLen k2 w ns Kb := by
  simp only [lookB, List.length_append, length_shB, length_scanB, lookLen]

/-- **The lookup circuit.** The final signal state encodes the decoder run on the body bits,
started from `rem (U >>> S)` where `U` is the slot register value and `S` the scale. -/
theorem lookB_spec {B k2 w ns Kb f0 t1 : ℕ} {sx xs u : ℕ → ℕ} {n : ℕ} {V : ℕ → Bool}
    (hsx : ∀ j < ns, sx j < n) (hxs : ∀ i < Kb, xs i < n) (hu : ∀ i < w, u i < n)
    (hf0 : f0 < n) (ht1 : t1 < n) (hV0 : V f0 = false) (hV1 : V t1 = true)
    (h : ConsC V n (lookB B k2 w ns Kb f0 t1 sx xs u n).1) :
    SSLt B k2 w (lookB B k2 w ns Kb f0 t1 sx xs u n).2 (n + lookLen k2 w ns Kb) ∧
    Enc B k2 w V (lookB B k2 w ns Kb f0 t1 sx xs u n).2
      (frun B (2 ^ k2) ⟨0, 0, false,
        .rem ((bv w fun i => V (u i)) >>> (bv ns fun j => V (sx j)))⟩ (bodyBits V xs Kb)) := by
  unfold lookB at h ⊢
  rw [consC_append, length_shB] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hrlt, hrv⟩ := shB_spec hsx hf0 hV0 hu h1
  set r₀ := (shB sx f0 w ns n u).2 with hr₀
  have hb : SSLt B k2 w (initSS f0 t1 r₀) (n + 3 * w * ns) := by
    refine ⟨fun i _ => ?_, fun _ _ => by simp [initSS]; omega, by simp [initSS]; omega,
      fun i hi => hrlt i hi, by simp [initSS]; omega, fun _ _ => by simp [initSS]; omega,
      by simp [initSS]; omega⟩
    simp only [initSS]; split_ifs <;> omega
  set U := bv w fun i => V (u i)
  set S := bv ns fun j => V (sx j)
  have hUlt : U >>> S < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (bv_lt _ _)
  have henc : Enc B k2 w V (initSS f0 t1 r₀) ⟨0, 0, false, .rem (U >>> S)⟩ := by
    refine ⟨Nat.zero_le _, fun i _ => ?_, by positivity, fun i _ => ?_, by simp [initSS, hV0], ?_⟩
    · simp only [initSS]
      split_ifs with h0
      · subst h0; simp [hV1]
      · simp [hV0, h0]
    · simp [initSS, hV0]
    · refine ⟨by simp [initSS, hV0], fun i _ => by simp [initSS, hV0], by simp [initSS, hV0],
        hUlt, fun i hi => ?_⟩
      simp only [initSS]
      exact hrv i hi
  have := scanB_spec (fun i hi => by have := hxs i hi; omega) (by omega) hV0 hb henc h2
  refine ⟨?_, this.2⟩
  have h3 := this.1
  unfold lookLen
  rwa [Nat.add_assoc] at h3

end SLP

end Micro

end Graded
