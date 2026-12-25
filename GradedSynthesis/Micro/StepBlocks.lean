import GradedSynthesis.Micro.Build

/-!
# Sub-blocks of one decoder step

Each block is a short straight-line program placed at an offset `n`; all of its external inputs
are signals below `n`.

* `modeB` — the end-of-unary flag `bar` and the next unary-mode flag;
* `flag1B`, `flag2B` — the write, hit and decrement flags;
* `nltB` — the flag `[∃ j ≥ e, r_j = 1]` (i.e. `r ≥ 2^e`) for a one-hot exponent;
* `decB` — conditional subtraction of `2^e` (borrow chain `borrowF`);
* `incB` — ripple-carry increment (`carryF`);
* `outB`, `osB` — conditional XOR of the current Pauli index and sign into the output.
-/

namespace Graded

namespace Micro

namespace SLP

variable {V : ℕ → Bool}

/-! ### Mode and flags -/

/-- `bar = m_{B+1} ∧ ¬x` at `n`; the new unary flag `m_B ∨ (m_{B+1} ∧ x)` at `n + 2`. -/
def modeB (n mB1 mB x : ℕ) : List G := [gAndN mB1 x, gAnd mB1 x, gOr mB (n + 1)]

@[simp] lemma length_modeB (n mB1 mB x : ℕ) : (modeB n mB1 mB x).length = 3 := rfl

lemma modeB_spec {n mB1 mB x : ℕ} (h1 : mB1 < n) (h2 : mB < n) (hx : x < n)
    (h : ConsC V n (modeB n mB1 mB x)) :
    V n = (V mB1 && !V x) ∧ V (n + 2) = (V mB || (V mB1 && V x)) := by
  unfold modeB at h
  rw [consC_cons, consC_cons, consC_singleton] at h
  obtain ⟨h0, h1', h2'⟩ := h
  rw [evq_gAndN V h1 hx] at h0
  rw [evq_gAnd V (by omega) (by omega)] at h1'
  rw [show n + 1 + 1 = n + 2 by omega, evq_gOr V (by omega) (by omega)] at h2'
  exact ⟨h0, by rw [h2', h1']⟩

/-- `write = x ∧ ¬m_0` at `n`; `wf = write ∧ ¬fd` at `n + 1`. -/
def flag1B (n x m0 fd : ℕ) : List G := [gAndN x m0, gAndN n fd]

@[simp] lemma length_flag1B (n x m0 fd : ℕ) : (flag1B n x m0 fd).length = 2 := rfl

lemma flag1B_spec {n x m0 fd : ℕ} (hx : x < n) (hm : m0 < n) (hf : fd < n)
    (h : ConsC V n (flag1B n x m0 fd)) :
    V n = (V x && !V m0) ∧ V (n + 1) = (V x && !V m0 && !V fd) := by
  unfold flag1B at h
  rw [consC_cons, consC_singleton] at h
  obtain ⟨h0, h1⟩ := h
  rw [evq_gAndN V hx hm] at h0
  rw [evq_gAndN V (by omega) (by omega)] at h1
  exact ⟨h0, by rw [h1, h0]⟩

/-- `hit = wf ∧ ¬nlt` at `n`, `dec = wf ∧ nlt` at `n + 1`, `fd' = fd ∨ hit` at `n + 2`. -/
def flag2B (n wf nlt fd : ℕ) : List G := [gAndN wf nlt, gAnd wf nlt, gOr fd n]

@[simp] lemma length_flag2B (n wf nlt fd : ℕ) : (flag2B n wf nlt fd).length = 3 := rfl

lemma flag2B_spec {n wf nlt fd : ℕ} (hw : wf < n) (hl : nlt < n) (hf : fd < n)
    (h : ConsC V n (flag2B n wf nlt fd)) :
    V n = (V wf && !V nlt) ∧ V (n + 1) = (V wf && V nlt) ∧ V (n + 2) = (V fd || V n) := by
  unfold flag2B at h
  rw [consC_cons, consC_cons, consC_singleton] at h
  obtain ⟨h0, h1, h2⟩ := h
  rw [evq_gAndN V hw hl] at h0
  rw [evq_gAnd V (by omega) (by omega)] at h1
  rw [show n + 1 + 1 = n + 2 by omega, evq_gOr V (by omega) (by omega)] at h2
  exact ⟨h0, h1, h2⟩

/-! ### The comparison `r ≥ 2^e` -/

/-- Gates of position `i`: `ge_i = ge_{i-1} ∨ d_i`, `h_i = ge_i ∧ r_i`, `nlt_i = nlt_{i-1} ∨ h_i`
at `n + 3i`, `n + 3i + 1`, `n + 3i + 2`. -/
def nltGates (n : ℕ) (d r : ℕ → ℕ) (f0 : ℕ) (i : ℕ) : List G :=
  [gOr (if i = 0 then f0 else n + 3 * (i - 1)) (d i), gAnd (n + 3 * i) (r i),
    gOr (if i = 0 then f0 else n + 3 * (i - 1) + 2) (n + 3 * i + 1)]

def nltB (n : ℕ) (d r : ℕ → ℕ) (f0 w : ℕ) : List G := (List.range w).flatMap (nltGates n d r f0)

def nltOut (n f0 w : ℕ) : ℕ := if w = 0 then f0 else n + 3 * (w - 1) + 2

@[simp] lemma length_nltB (n : ℕ) (d r : ℕ → ℕ) (f0 w : ℕ) : (nltB n d r f0 w).length = 3 * w :=
  length_flatMap_range (nltGates n d r f0) (c := 3) (fun _ => rfl) w

lemma nltOut_lt {n f0 w : ℕ} (hf0 : f0 < n) : nltOut n f0 w < n + 3 * w := by
  unfold nltOut; split_ifs <;> omega

lemma nltB_spec {n : ℕ} {d r : ℕ → ℕ} {f0 w : ℕ} (hd : ∀ i < w, d i < n)
    (hr : ∀ i < w, r i < n) (hf0 : f0 < n) (hV0 : V f0 = false) (e : ℕ)
    (he : ∀ i < w, V (d i) = decide (e = i)) (h : ConsC V n (nltB n d r f0 w)) :
    V (nltOut n f0 w) = decide (∃ j < w, e ≤ j ∧ V (r j) = true) := by
  unfold nltB at h
  rw [consC_flatMap_range (nltGates n d r f0) (c := 3) (fun _ => rfl)] at h
  have key : ∀ i < w, V (n + 3 * i) = decide (e ≤ i) ∧
      V (n + 3 * i + 2) = decide (∃ j ≤ i, e ≤ j ∧ V (r j) = true) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hc := h 0 hi
      unfold nltGates at hc
      rw [consC_cons, consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1, h2⟩ := hc
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at h0 h1 h2
      rw [evq_gOr V (by omega) (by have := hd 0 hi; omega), hV0, he 0 hi] at h0
      rw [evq_gAnd V (by omega) (by have := hr 0 hi; omega)] at h1
      rw [show n + 1 + 1 = n + 2 by omega, evq_gOr V (by omega) (by omega), hV0] at h2
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨by rw [h0]; simp [Nat.le_zero, eq_comm], ?_⟩
      rw [h2, h1, h0]
      cases hv : V (r 0) <;> by_cases he0 : e = 0 <;> simp [he0, hv]
    | succ i ih =>
      intro hi
      obtain ⟨ihg, ihn⟩ := ih (by omega)
      have hc := h (i + 1) hi
      unfold nltGates at hc
      rw [consC_cons, consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1, h2⟩ := hc
      simp only [show i + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel] at h0 h1 h2
      rw [evq_gOr V (by omega) (by have := hd (i + 1) hi; omega), ihg, he _ hi] at h0
      rw [evq_gAnd V (by omega) (by have := hr (i + 1) hi; omega)] at h1
      rw [show n + 3 * (i + 1) + 1 + 1 = n + 3 * (i + 1) + 2 by omega,
        evq_gOr V (by omega) (by omega), ihn] at h2
      have hg : V (n + 3 * (i + 1)) = decide (e ≤ i + 1) := by
        rw [h0]
        by_cases h1' : e ≤ i
        · simp [h1', show e ≤ i + 1 by omega]
        · by_cases h2' : e = i + 1 <;> simp [h1', h2'] <;> omega
      refine ⟨hg, ?_⟩
      rw [h2, h1, hg]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro (⟨j, hj, hej, hrj⟩ | ⟨hei, hri⟩)
        · exact ⟨j, by omega, hej, hrj⟩
        · exact ⟨i + 1, le_rfl, hei, hri⟩
      · rintro ⟨j, hj, hej, hrj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj' | rfl
        · exact Or.inl ⟨j, by omega, hej, hrj⟩
        · exact Or.inr ⟨hej, hrj⟩
  unfold nltOut
  split_ifs with hw
  · subst hw; simp [hV0]
  · rw [(key (w - 1) (by omega)).2]
    apply Bool.eq_iff_iff.2
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩

/-! ### Conditional subtraction of `2^e` -/

/-- Gates of position `i`: `t_i = z_{i-1} ∧ ¬r_{i-1}`, `z_i = d_i ∨ t_i`, `u_i = dec ∧ z_i`,
`r'_i = r_i ⊕ u_i` at `n + 4i, …, n + 4i + 3`. -/
def decGates (n : ℕ) (d r : ℕ → ℕ) (dec f0 : ℕ) (i : ℕ) : List G :=
  [gAndN (if i = 0 then f0 else n + 4 * (i - 1) + 1) (if i = 0 then f0 else r (i - 1)),
    gOr (d i) (n + 4 * i), gAnd dec (n + 4 * i + 1), gXor (r i) (n + 4 * i + 2)]

def decB (n : ℕ) (d r : ℕ → ℕ) (dec f0 w : ℕ) : List G :=
  (List.range w).flatMap (decGates n d r dec f0)

@[simp] lemma length_decB (n : ℕ) (d r : ℕ → ℕ) (dec f0 w : ℕ) :
    (decB n d r dec f0 w).length = 4 * w :=
  length_flatMap_range (decGates n d r dec f0) (c := 4) (fun _ => rfl) w

lemma decB_spec {n : ℕ} {d r : ℕ → ℕ} {dec f0 w : ℕ} (hd : ∀ i < w, d i < n)
    (hr : ∀ i < w, r i < n) (hdec : dec < n) (hf0 : f0 < n) (hV0 : V f0 = false) (e : ℕ)
    (he : ∀ i < w, V (d i) = decide (e = i)) (h : ConsC V n (decB n d r dec f0 w)) :
    ∀ i < w, V (n + 4 * i + 3) = (V (r i) ^^ (V dec && borrowF e (fun j => V (r j)) i)) := by
  unfold decB at h
  rw [consC_flatMap_range (decGates n d r dec f0) (c := 4) (fun _ => rfl)] at h
  have key : ∀ i < w, V (n + 4 * i + 1) = borrowF e (fun j => V (r j)) i ∧
      V (n + 4 * i + 3) = (V (r i) ^^ (V dec && borrowF e (fun j => V (r j)) i)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hc := h 0 hi
      unfold decGates at hc
      rw [consC_cons, consC_cons, consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1, h2, h3⟩ := hc
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at h0 h1 h2 h3
      rw [evq_gAndN V (by omega) (by omega), hV0] at h0
      rw [evq_gOr V (by have := hd 0 hi; omega) (by omega), he 0 hi, h0] at h1
      rw [show n + 1 + 1 = n + 2 by omega, evq_gAnd V (by omega) (by omega), h1] at h2
      rw [show n + 2 + 1 = n + 3 by omega, evq_gXor V (by have := hr 0 hi; omega)
        (by omega), h2] at h3
      have hb : borrowF e (fun j => V (r j)) 0 = decide (e = 0) := rfl
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨by rw [h1, hb]; simp, by rw [h3, hb]; simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨ihz, -⟩ := ih (by omega)
      have hc := h (i + 1) hi
      unfold decGates at hc
      rw [consC_cons, consC_cons, consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1, h2, h3⟩ := hc
      simp only [show i + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel] at h0 h1 h2 h3
      rw [evq_gAndN V (by omega) (by have := hr i (by omega); omega), ihz] at h0
      rw [evq_gOr V (by have := hd (i + 1) hi; omega) (by omega), he _ hi, h0] at h1
      rw [show n + 4 * (i + 1) + 1 + 1 = n + 4 * (i + 1) + 2 by omega,
        evq_gAnd V (by omega) (by omega), h1] at h2
      rw [show n + 4 * (i + 1) + 2 + 1 = n + 4 * (i + 1) + 3 by omega,
        evq_gXor V (by have := hr (i + 1) hi; omega) (by omega), h2] at h3
      have hb : borrowF e (fun j => V (r j)) (i + 1) =
          (decide (e = i + 1) || (borrowF e (fun j => V (r j)) i && !V (r i))) := rfl
      exact ⟨by rw [h1, hb], by rw [h3, hb]⟩
  exact fun i hi => (key i hi).2

/-! ### Increment -/

/-- Gates of position `i`: `s_i = p_i ⊕ c_i`, `c_{i+1} = p_i ∧ c_i` at `n + 2i`, `n + 2i + 1`
(`c_0 = c0`). -/
def incGates (n : ℕ) (p : ℕ → ℕ) (c0 : ℕ) (i : ℕ) : List G :=
  [gXor (p i) (if i = 0 then c0 else n + 2 * (i - 1) + 1),
    gAnd (p i) (if i = 0 then c0 else n + 2 * (i - 1) + 1)]

def incB (n : ℕ) (p : ℕ → ℕ) (c0 k2 : ℕ) : List G := (List.range k2).flatMap (incGates n p c0)

@[simp] lemma length_incB (n : ℕ) (p : ℕ → ℕ) (c0 k2 : ℕ) : (incB n p c0 k2).length = 2 * k2 :=
  length_flatMap_range (incGates n p c0) (c := 2) (fun _ => rfl) k2

lemma incB_spec {n : ℕ} {p : ℕ → ℕ} {c0 k2 : ℕ} (hp : ∀ i < k2, p i < n) (hc0 : c0 < n)
    (h : ConsC V n (incB n p c0 k2)) :
    ∀ i < k2, V (n + 2 * i) = (V (p i) ^^ carryF (V c0) (fun j => V (p j)) i) := by
  unfold incB at h
  rw [consC_flatMap_range (incGates n p c0) (c := 2) (fun _ => rfl)] at h
  have key : ∀ i < k2, V (n + 2 * i) = (V (p i) ^^ carryF (V c0) (fun j => V (p j)) i) ∧
      V (n + 2 * i + 1) = carryF (V c0) (fun j => V (p j)) (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hc := h 0 hi
      unfold incGates at hc
      rw [consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1⟩ := hc
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at h0 h1
      rw [evq_gXor V (hp 0 hi) hc0] at h0
      rw [evq_gAnd V (by have := hp 0 hi; omega) (by omega)] at h1
      exact ⟨h0, by rw [h1]; rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨-, ihc⟩ := ih (by omega)
      have hc := h (i + 1) hi
      unfold incGates at hc
      rw [consC_cons, consC_singleton] at hc
      obtain ⟨h0, h1⟩ := hc
      simp only [show i + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel] at h0 h1
      rw [evq_gXor V (by have := hp (i + 1) hi; omega) (by omega), ihc] at h0
      rw [evq_gAnd V (by have := hp (i + 1) hi; omega) (by omega), ihc] at h1
      exact ⟨h0, by rw [h1]; rfl⟩
  exact fun i hi => (key i hi).1

/-! ### Output update -/

/-- Gates of position `i`: `h_i = hit ∧ p_i`, `ob'_i = ob_i ⊕ h_i` at `n + 2i`, `n + 2i + 1`. -/
def outGates (n hit : ℕ) (p ob : ℕ → ℕ) (i : ℕ) : List G :=
  [gAnd hit (p i), gXor (ob i) (n + 2 * i)]

def outB (n hit : ℕ) (p ob : ℕ → ℕ) (k2 : ℕ) : List G :=
  (List.range k2).flatMap (outGates n hit p ob)

@[simp] lemma length_outB (n hit : ℕ) (p ob : ℕ → ℕ) (k2 : ℕ) :
    (outB n hit p ob k2).length = 2 * k2 :=
  length_flatMap_range (outGates n hit p ob) (c := 2) (fun _ => rfl) k2

lemma outB_spec {n hit : ℕ} {p ob : ℕ → ℕ} {k2 : ℕ} (hh : hit < n) (hp : ∀ i < k2, p i < n)
    (hob : ∀ i < k2, ob i < n) (h : ConsC V n (outB n hit p ob k2)) :
    ∀ i < k2, V (n + 2 * i + 1) = (V (ob i) ^^ (V hit && V (p i))) := by
  intro i hi
  unfold outB at h
  rw [consC_flatMap_range (outGates n hit p ob) (c := 2) (fun _ => rfl)] at h
  have hc := h i hi
  unfold outGates at hc
  rw [consC_cons, consC_singleton] at hc
  obtain ⟨h0, h1⟩ := hc
  rw [evq_gAnd V (by omega) (by have := hp i hi; omega)] at h0
  rw [evq_gXor V (by have := hob i hi; omega) (by omega), h0] at h1
  exact h1

/-- `h = hit ∧ sg` at `n`, `os' = os ⊕ h` at `n + 1`. -/
def osB (n hit sg os : ℕ) : List G := [gAnd hit sg, gXor os n]

@[simp] lemma length_osB (n hit sg os : ℕ) : (osB n hit sg os).length = 2 := rfl

lemma osB_spec {n hit sg os : ℕ} (hh : hit < n) (hs : sg < n) (ho : os < n)
    (h : ConsC V n (osB n hit sg os)) : V (n + 1) = (V os ^^ (V hit && V sg)) := by
  unfold osB at h
  rw [consC_cons, consC_singleton] at h
  obtain ⟨h0, h1⟩ := h
  rw [evq_gAnd V hh hs] at h0
  rw [evq_gXor V (by omega) (by omega), h0] at h1
  exact h1

end SLP

end Micro

end Graded
