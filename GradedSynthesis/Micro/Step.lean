import GradedSynthesis.Micro.StepBlocks
import GradedSynthesis.Micro.FSM

/-!
# One step of the decoder as a straight-line program

The decoder state is held in signals (`SS`): the mode one-hot `m` (positions `0, …, B+1`), the
Pauli counter `p` (`k2` bits), the current sign `sg`, the remaining count `r` (`w` bits), the
found flag `fd`, the output Pauli index `ob` (`k2` bits) and the output sign `os`.
`Enc` relates a signal state to an abstract state `FS` (`Micro/FSM.lean`). `stepB` is one step;
`stepB_spec` shows it implements `fstep` on encoded states (`13 + 7w + 4k2` gates).
-/

namespace Graded

namespace Micro

namespace SLP

/-- A decoder state held in signals. -/
structure SS where
  m : ℕ → ℕ
  p : ℕ → ℕ
  sg : ℕ
  r : ℕ → ℕ
  fd : ℕ
  ob : ℕ → ℕ
  os : ℕ

/-- Encoding of the lookup state. -/
def EncL (k2 w : ℕ) (V : ℕ → Bool) (s : SS) : LSt → Prop
  | .found oP oS => V s.fd = true ∧ oP < 2 ^ k2 ∧ (∀ i < k2, V (s.ob i) = oP.testBit i) ∧
      V s.os = oS
  | .rem r => V s.fd = false ∧ (∀ i < k2, V (s.ob i) = false) ∧ V s.os = false ∧ r < 2 ^ w ∧
      ∀ i < w, V (s.r i) = r.testBit i

/-- Encoding of an abstract decoder state. -/
def Enc (B k2 w : ℕ) (V : ℕ → Bool) (s : SS) (st : FS) : Prop :=
  st.μ ≤ B + 1 ∧ (∀ i ≤ B + 1, V (s.m i) = decide (i = st.μ)) ∧ st.p < 2 ^ k2 ∧
    (∀ i < k2, V (s.p i) = st.p.testBit i) ∧ V s.sg = st.sg ∧ EncL k2 w V s st.L

/-- All signals of the state lie below `n`. -/
def SSLt (B k2 w : ℕ) (s : SS) (n : ℕ) : Prop :=
  (∀ i ≤ B + 1, s.m i < n) ∧ (∀ i < k2, s.p i < n) ∧ s.sg < n ∧ (∀ i < w, s.r i < n) ∧
    s.fd < n ∧ (∀ i < k2, s.ob i < n) ∧ s.os < n

/-- The exponent indicator `d_i = [μ = i + 1]` (`f0` beyond `B`). -/
def dsig (B f0 : ℕ) (m : ℕ → ℕ) (i : ℕ) : ℕ := if i ≤ B then m (i + 1) else f0

/-- The gates of one step at offset `n` with input bit signal `x`. -/
def stepG (B k2 w f0 n : ℕ) (s : SS) (x : ℕ) : List G :=
  modeB n (s.m (B + 1)) (s.m B) x ++
  (flag1B (n + 3) x (s.m 0) s.fd ++
  (nltB (n + 3 + 2) (dsig B f0 s.m) s.r f0 w ++
  (flag2B (n + 3 + 2 + 3 * w) (n + 3 + 1) (nltOut (n + 3 + 2) f0 w) s.fd ++
  (decB (n + 3 + 2 + 3 * w + 3) (dsig B f0 s.m) s.r (n + 3 + 2 + 3 * w + 1) f0 w ++
  (incB (n + 3 + 2 + 3 * w + 3 + 4 * w) s.p n k2 ++
  (muxB (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2) (s.m 0) x s.sg ++
  (outB (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3) (n + 3 + 2 + 3 * w) s.p s.ob k2 ++
    osB (n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * k2) (n + 3 + 2 + 3 * w) s.sg
      s.os)))))))

/-- The state after one step. -/
def stepS (B k2 w n : ℕ) (s : SS) : SS where
  m := fun i => if i = 0 then n else if i ≤ B then s.m (i - 1) else n + 2
  p := fun i => n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * i
  sg := n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 2
  r := fun i => n + 3 + 2 + 3 * w + 3 + 4 * i + 3
  fd := n + 3 + 2 + 3 * w + 2
  ob := fun i => n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * i + 1
  os := n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * k2 + 1

/-- Number of gates of one step. -/
def stepLen (k2 w : ℕ) : ℕ := 13 + 7 * w + 4 * k2

lemma length_stepG (B k2 w f0 n : ℕ) (s : SS) (x : ℕ) :
    (stepG B k2 w f0 n s x).length = stepLen k2 w := by
  simp only [stepG, List.length_append, length_modeB, length_flag1B, length_nltB, length_flag2B,
    length_decB, length_incB, length_muxB, length_outB, length_osB, stepLen]
  ring

lemma stepS_lt (B k2 w n : ℕ) (s : SS) (hs : SSLt B k2 w s n) :
    SSLt B k2 w (stepS B k2 w n s) (n + stepLen k2 w) := by
  obtain ⟨hm, -, -, -, -, -, -⟩ := hs
  unfold SSLt stepLen
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_, fun i hi => ?_, ?_⟩
  · show (if i = 0 then n else if i ≤ B then s.m (i - 1) else n + 2) < _
    split_ifs with h1 h2
    · omega
    · have := hm (i - 1) (by omega); omega
    · omega
  · show n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * i < _; omega
  · show n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 2 < _; omega
  · show n + 3 + 2 + 3 * w + 3 + 4 * i + 3 < _; omega
  · show n + 3 + 2 + 3 * w + 2 < _; omega
  · show n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * i + 1 < _; omega
  · show n + 3 + 2 + 3 * w + 3 + 4 * w + 2 * k2 + 3 + 2 * k2 + 1 < _; omega

/-! ### Congruence of the chains -/

lemma carryF_congr {c : Bool} {b b' : ℕ → Bool} {i : ℕ} (h : ∀ j < i, b j = b' j) :
    carryF c b i = carryF c b' i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [carryF]; rw [h i (by omega), ih (fun j hj => h j (by omega))]

lemma borrowF_congr {e : ℕ} {b b' : ℕ → Bool} {i : ℕ} (h : ∀ j < i, b j = b' j) :
    borrowF e b i = borrowF e b' i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [borrowF]; rw [h i (by omega), ih (fun j hj => h j (by omega))]

/-! ### The abstract effect, piece by piece -/

lemma mode_step {B μ : ℕ} (hμ : μ ≤ B + 1) (x : Bool) (mv : ℕ → Bool)
    (hm : ∀ i ≤ B + 1, mv i = decide (i = μ)) (a c : Bool) (ha : a = (mv (B + 1) && !x))
    (hc : c = (mv B || (mv (B + 1) && x))) (i : ℕ) (hi : i ≤ B + 1) :
    (if i = 0 then a else if i ≤ B then mv (i - 1) else c) =
      decide (i = (if μ = B + 1 ∧ x = false then 0 else if μ ≤ B then μ + 1 else μ)) := by
  set μ' := (if μ = B + 1 ∧ x = false then 0 else if μ ≤ B then μ + 1 else μ) with hμ'
  have hz : μ' = 0 ↔ (μ = B + 1 ∧ x = false) := by
    by_cases h1 : μ = B + 1 ∧ x = false
    · rw [hμ', if_pos h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
    · simp only [hμ', if_neg h1]
      constructor
      · intro h
        split_ifs at h with h2 <;> omega
      · intro h; exact absurd h h1
  have hmid : ∀ j, 1 ≤ j → j ≤ B → (μ' = j ↔ μ = j - 1) := by
    intro j hj1 hj2
    by_cases h1 : μ = B + 1 ∧ x = false
    · simp only [hμ', if_pos h1]
      obtain ⟨h1a, -⟩ := h1
      constructor <;> intro h <;> omega
    · simp only [hμ', if_neg h1]
      split_ifs with h2
      · constructor <;> intro h <;> omega
      · constructor <;> intro h <;> omega
  have htop : μ' = B + 1 ↔ (μ = B ∨ (μ = B + 1 ∧ x = true)) := by
    by_cases h1 : μ = B + 1 ∧ x = false
    · simp only [hμ', if_pos h1]
      obtain ⟨h1a, h1b⟩ := h1
      constructor
      · intro h; omega
      · rintro (h | ⟨-, h⟩)
        · omega
        · rw [h1b] at h; exact absurd h (by decide)
    · simp only [hμ', if_neg h1]
      split_ifs with h2
      · constructor
        · intro h; left; omega
        · rintro (h | ⟨h, -⟩) <;> omega
      · have hμB : μ = B + 1 := by omega
        constructor
        · intro _; right; refine ⟨hμB, ?_⟩
          cases x
          · exact absurd ⟨hμB, rfl⟩ h1
          · rfl
        · intro _; omega
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl, ha, hm (B + 1) le_rfl, eq_comm (a := 0), hz]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2⟩
  · rw [if_neg h0]
    by_cases hiB : i ≤ B
    · rw [if_pos hiB, hm (i - 1) (by omega), eq_comm (a := i), hmid i (by omega) hiB]
      simp only [decide_eq_true_eq]
      constructor <;> intro h <;> omega
    · rw [if_neg hiB, hc, hm B (by omega), hm (B + 1) le_rfl]
      have hi' : i = B + 1 := by omega
      subst hi'
      rw [show (B + 1 = μ') ↔ (μ = B ∨ (μ = B + 1 ∧ x = true)) from eq_comm.trans htop]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨h1.symm, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨h1.symm, h2⟩

lemma carryF_false (b : ℕ → Bool) (i : ℕ) : carryF false b i = false := by
  induction i with
  | zero => rfl
  | succ i ih => simp [carryF, ih]

lemma p_step {k2 p : ℕ} (hp : p < 2 ^ k2) (bar : Bool) (pv : ℕ → Bool)
    (hpv : ∀ i < k2, pv i = p.testBit i) (i : ℕ) (hi : i < k2) :
    (pv i ^^ carryF bar pv i) = (if bar then (p + 1) % 2 ^ k2 else p).testBit i := by
  rw [hpv i hi, carryF_congr (fun j hj => hpv j (by omega))]
  have := testBit_add_toNat p bar i
  cases bar
  · simp [carryF_false]
  · simp only [Bool.toNat_true] at this
    simp only [if_true, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
    exact this.symm

lemma p_step_lt {k2 p : ℕ} (hp : p < 2 ^ k2) (c : Prop) [Decidable c] :
    (if c then (p + 1) % 2 ^ k2 else p) < 2 ^ k2 := by
  split_ifs
  · exact Nat.mod_lt _ (by positivity)
  · exact hp

/-! ### The step theorem -/

theorem stepB_spec {B k2 w f0 n x : ℕ} {s : SS} {st : FS} {V : ℕ → Bool}
    (hf0 : f0 < n) (hV0 : V f0 = false) (hx : x < n)
    (hb : SSLt B k2 w s n) (henc : Enc B k2 w V s st)
    (h : ConsC V n (stepG B k2 w f0 n s x)) :
    Enc B k2 w V (stepS B k2 w n s) (fstep B (2 ^ k2) st (V x)) := by
  obtain ⟨hbm, hbp, hbsg, hbr, hbfd, hbob, hbos⟩ := hb
  obtain ⟨hμ, hm, hp, hpv, hsg, hL⟩ := henc
  rw [stepG, consC_append, length_modeB] at h
  obtain ⟨hA, h⟩ := h
  rw [consC_append, length_flag1B] at h
  obtain ⟨hB', h⟩ := h
  rw [consC_append, length_nltB] at h
  obtain ⟨hC, h⟩ := h
  rw [consC_append, length_flag2B] at h
  obtain ⟨hD, h⟩ := h
  rw [consC_append, length_decB] at h
  obtain ⟨hE, h⟩ := h
  rw [consC_append, length_incB] at h
  obtain ⟨hF, h⟩ := h
  rw [consC_append, length_muxB] at h
  obtain ⟨hG, h⟩ := h
  rw [consC_append, length_outB] at h
  obtain ⟨hH, hI⟩ := h
  -- the mode block
  obtain ⟨vbar, vmU⟩ := modeB_spec (hbm _ le_rfl) (hbm B (by omega)) hx hA
  -- the first flags
  obtain ⟨vwr, vwf⟩ := flag1B_spec (by omega) (by have := hbm 0 (by omega); omega)
    (by omega) hB'
  -- the exponent indicators
  set e : ℕ := if st.μ = 0 then w else st.μ - 1 with he_def
  have hd_lt : ∀ i < w, dsig B f0 s.m i < n := by
    intro i _; unfold dsig; split_ifs with h1
    · exact hbm _ (by omega)
    · exact hf0
  have hde : ∀ i < w, V (dsig B f0 s.m i) = decide (e = i) := by
    intro i hi
    unfold dsig
    split_ifs with h1
    · rw [hm (i + 1) (by omega), he_def]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      split_ifs <;> omega
    · rw [hV0, he_def]
      symm; apply decide_eq_false
      split_ifs <;> omega
  -- comparison with `2^e`
  have vnlt := nltB_spec (n := n + 3 + 2) (fun i hi => by have := hd_lt i hi; omega)
    (fun i hi => by have := hbr i hi; omega) (by omega) hV0 e hde hC
  -- second flags
  obtain ⟨vhit, vdec, vfd⟩ := flag2B_spec (by omega) (nltOut_lt (by omega))
    (by omega) hD
  -- subtraction
  have vr := decB_spec (fun i hi => by have := hd_lt i hi; omega)
    (fun i hi => by have := hbr i hi; omega) (by omega) (by omega) hV0 e hde hE
  -- increment
  have vp := incB_spec (fun i hi => by have := hbp i hi; omega) (by omega) hF
  -- sign
  have vsg := muxB_spec (by have := hbm 0 (by omega); omega) (by omega) (by omega) hG
  -- outputs
  have vob := outB_spec (by omega) (fun i hi => by have := hbp i hi; omega)
    (fun i hi => by have := hbob i hi; omega) hH
  have vos := osB_spec (by omega) (by omega) (by omega) hI
  -- assemble
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fstep]; split_ifs <;> omega
  · intro i hi
    simp only [stepS, fstep]
    rw [apply_ite V, apply_ite V]
    exact mode_step hμ (V x) (fun j => V (s.m j)) hm (V n) (V (n + 2)) vbar vmU i hi
  · simp only [fstep]; exact p_step_lt hp _
  · intro i hi
    simp only [stepS, fstep]
    rw [vp i hi]
    have := p_step hp (V n) (fun j => V (s.p j)) hpv i hi
    rw [this, vbar, hm (B + 1) le_rfl]
    by_cases hc : st.μ = B + 1 ∧ V x = false
    · rw [if_pos hc, if_pos (by simp [hc.1, hc.2])]
    · rw [if_neg hc, if_neg]
      intro h'
      apply hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h'
      exact ⟨h'.1.symm, h'.2⟩
  · simp only [stepS, fstep]
    rw [vsg, hm 0 (by omega), hsg]
    by_cases h0 : st.μ = 0
    · simp [h0]
    · simp [h0, Ne.symm h0]
  · -- the lookup state
    have hm0 : V (s.m 0) = decide (0 = st.μ) := hm 0 (by omega)
    simp only [stepS, fstep]
    cases hLc : st.L with
    | found oP oS =>
      rw [hLc] at hL
      obtain ⟨hfd, hoP, hob, hos⟩ := hL
      have hwf : V (n + 3 + 1) = false := by rw [vwf, hfd]; simp
      have hhit : V (n + 3 + 2 + 3 * w) = false := by rw [vhit, hwf]; simp
      split_ifs
      all_goals
        try simp only [consume_found]
        refine ⟨by rw [vfd, hfd]; simp, hoP, fun i hi => ?_, ?_⟩
        · rw [vob i hi, hhit, hob i hi]; simp
        · rw [vos, hhit, hos]; simp
    | rem r =>
      rw [hLc] at hL
      obtain ⟨hfd, hob, hos, hrlt, hrv⟩ := hL
      by_cases hw : V x = true ∧ st.μ ≠ 0
      · rw [if_pos hw]
        obtain ⟨hxv, hμ0⟩ := hw
        have he : e = st.μ - 1 := by rw [he_def, if_neg hμ0]
        have hwf : V (n + 3 + 1) = true := by
          rw [vwf, hxv, hm0, hfd]; simp [Ne.symm hμ0]
        have hnltv : V (nltOut (n + 3 + 2) f0 w) = !decide (r < 2 ^ (st.μ - 1)) := by
          rw [vnlt, ← he]
          apply Bool.eq_iff_iff.2
          simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [lt_two_pow_iff' hrlt]
          constructor
          · rintro ⟨j, hj, hej, hrj⟩ hall
            have := hall j hj hej
            rw [hrv j hj] at hrj
            rw [this] at hrj; exact absurd hrj (by decide)
          · intro hnot
            by_contra hcon
            apply hnot
            intro j hj hej
            by_contra hrj
            exact hcon ⟨j, hj, hej, by rw [hrv j hj]; simpa using hrj⟩
        simp only [consume]
        by_cases hlt : r < 2 ^ (st.μ - 1)
        · rw [if_pos hlt]
          have hhit : V (n + 3 + 2 + 3 * w) = true := by
            rw [vhit, hwf, hnltv, decide_eq_true hlt]; simp
          refine ⟨by rw [vfd, hhit]; simp, hp, fun i hi => ?_, ?_⟩
          · rw [vob i hi, hhit, hob i hi, hpv i hi]; simp
          · rw [vos, hhit, hos, hsg]; simp
        · rw [if_neg hlt]
          have hhit : V (n + 3 + 2 + 3 * w) = false := by
            rw [vhit, hwf, hnltv, decide_eq_false hlt]; simp
          have hdecv : V (n + 3 + 2 + 3 * w + 1) = true := by
            rw [vdec, hwf, hnltv, decide_eq_false hlt]; simp
          have hge : 2 ^ (st.μ - 1) ≤ r := by omega
          refine ⟨by rw [vfd, hfd, hhit]; simp, fun i hi => ?_, ?_, ?_, fun i hi => ?_⟩
          · rw [vob i hi, hhit, hob i hi]; simp
          · rw [vos, hhit, hos]; simp
          · exact lt_of_le_of_lt (Nat.sub_le _ _) hrlt
          · rw [vr i hi, hdecv, hrv i hi, testBit_sub_two_pow hge, ← he]
            simp only [Bool.true_and]
            congr 1
            exact borrowF_congr (fun j hj => hrv j (by omega))
      · rw [if_neg hw]
        have hwf : V (n + 3 + 1) = false := by
          rw [vwf, hm0, hfd]
          by_cases hxv : V x = true
          · have : st.μ = 0 := by by_contra h; exact hw ⟨hxv, h⟩
            simp [this]
          · simp at hxv; simp [hxv]
        have hhit : V (n + 3 + 2 + 3 * w) = false := by rw [vhit, hwf]; simp
        have hdecv : V (n + 3 + 2 + 3 * w + 1) = false := by rw [vdec, hwf]; simp
        refine ⟨by rw [vfd, hfd, hhit]; simp, fun i hi => ?_, ?_, hrlt, fun i hi => ?_⟩
        · rw [vob i hi, hhit, hob i hi]; simp
        · rw [vos, hhit, hos]; simp
        · rw [vr i hi, hdecv, hrv i hi]; simp

end SLP

end Micro

end Graded
