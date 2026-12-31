import GradedSynthesis.Gen.CrudeW

/-!
# One bit length for the numbers of the emitted description (Theorem 2.2)

The costs of the generator of the emitted description are charged per operation on numbers below
`2^Z` (`cB Z`). This file fixes one such bit length at the layout `l` (`4095 ≤ l`, `d = 2^l`) for
labels of `L` external bits:

* `XB l L = 2^{14} C₀² d⁶ 2^L`, a budget above every quantity bounded in `Gen/Crude.lean` and
  `Gen/CrudeW.lean` (for the calls, with `L_r + L_c ≤ L` and `L_i ≤ l + 1`);
* `ZX l L = 6l + L + 2C₀ + 25`, linear in `l + L` (`ZX_le`: `ZX l L ≤ (2C₀ + 31)(l + L + 1)`), with
  `2^{10} XB l L < 2^{ZX l L}` (`XB_lt_ZX`, `lt_ZX_of_le_XB`);
* the facts `…_lt_ZX`: `2^{10} x < 2^{ZX l L}` for every such quantity `x`, so that every sum of at
  most `2^{10}` of them is below `2^{ZX l L}`: the widths, banks, events, groups, square sides,
  triples, inner labels, colours, leaf strings, read widths, routers and routing ancillas of the
  plan; the wires and the scratch of the calls, the persistent wires, the work register and the
  temporaries of the root; the size condition and the gates of the root and the numbers of the
  selection circuit; the numbers handled by the annotation and the nodes of a description; the
  numbers of invocations; and the bit sizes themselves (`exps_lt_ZX`).
-/

namespace Graded

namespace Gen

namespace Crude

open Graded.Level Graded.Level.Pub Graded.Round Graded.Depth

/-! ### One bit length for all numbers -/

/-- **The budget of the numbers handled by the generator**: `XB l L = 2^{14} C₀² d⁶ 2^L`; every
quantity bounded in this file at the layout `l`, for labels of at most `L` external bits and
`l + 1` internal bits, is at most `XB l L`. -/
noncomputable def XB (l L : ℕ) : ℕ := 2 ^ 14 * (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L)

/-- **The bit length of the numbers handled by the generator**: `ZX l L = 6l + L + 2C₀ + 25`,
linear in `l + L` (`ZX_le`), with `2^{10} XB l L < 2^{ZX l L}` (`XB_lt_ZX`). -/
noncomputable def ZX (l L : ℕ) : ℕ := 6 * l + L + (2 * C₀ + 25)

/-- **The bit length is linear**: `ZX l L ≤ (2 C₀ + 31) (l + L + 1)`. -/
theorem ZX_le (l L : ℕ) : ZX l L ≤ (2 * C₀ + 31) * (l + L + 1) := by
  have h1 : 6 * l ≤ (2 * C₀ + 31) * l := Nat.mul_le_mul_right _ (by omega)
  have h2 : L ≤ (2 * C₀ + 31) * L := Nat.le_mul_of_pos_left _ (by omega)
  have e : (2 * C₀ + 31) * (l + L + 1) = (2 * C₀ + 31) * l + (2 * C₀ + 31) * L + (2 * C₀ + 31) := by
    ring
  unfold ZX
  omega

/-- The bit length is at least `6l + L + 25`. -/
theorem le_ZX (l L : ℕ) : 6 * l + L + 25 ≤ ZX l L := by
  unfold ZX
  omega

/-- **The budget is far below `2^{ZX}`**: `2^{10} XB l L < 2^{ZX l L}`. -/
theorem XB_lt_ZX (l L : ℕ) : 2 ^ 10 * XB l L < 2 ^ ZX l L := by
  have h1 : C₀ < 2 ^ C₀ := Nat.lt_two_pow_self
  have h2 : C₀ ^ 2 < (2 ^ C₀) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
  have e1 : 2 ^ ZX l L = 2 ^ 25 * ((2 ^ C₀) ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) := by
    unfold ZX
    ring
  have e2 : 2 ^ 10 * XB l L = 2 ^ 24 * (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) := by
    unfold XB
    ring
  have h3 : C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L < (2 ^ C₀) ^ 2 * (2 ^ l) ^ 6 * 2 ^ L :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2 (by positivity)) (by positivity)
  rw [e1, e2]
  omega

/-- **The quantities below the budget are far below `2^{ZX}`**: `2^{10} x < 2^{ZX l L}`; in
particular every sum of at most `2^{10}` such quantities is below `2^{ZX l L}`. -/
theorem lt_ZX_of_le_XB {l L x : ℕ} (h : x ≤ XB l L) : 2 ^ 10 * x < 2 ^ ZX l L :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (XB_lt_ZX l L)

/-- The monomials of the budget `V = c² D⁶ Y`, for `c, D, Y ≥ 1`. -/
lemma monoV6 {c D Y : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D) (hY : 1 ≤ Y) :
    1 ≤ c ^ 2 * D ^ 6 * Y ∧ D ≤ c ^ 2 * D ^ 6 * Y ∧ D ^ 2 ≤ c ^ 2 * D ^ 6 * Y ∧
      D ^ 3 ≤ c ^ 2 * D ^ 6 * Y ∧ c * D ≤ c ^ 2 * D ^ 6 * Y ∧
      c * (c * D) ≤ c ^ 2 * D ^ 6 * Y ∧ (3 * c + 7) * (c * D) ≤ 10 * (c ^ 2 * D ^ 6 * Y) ∧
      c ^ 2 * D ^ 5 * Y ≤ c ^ 2 * D ^ 6 * Y ∧ c ^ 2 * D ^ 2 * Y ≤ c ^ 2 * D ^ 6 * Y := by
  have hc2 : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  have hc1 : 0 < c ^ 2 := pow_pos hc 2
  have hD6 : 0 < D ^ 6 := pow_pos hD 6
  have d1 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
  have d2 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD (by norm_num)
  have d3 : D ^ 3 ≤ D ^ 5 := Nat.pow_le_pow_right hD (by norm_num)
  have d4 : D ^ 5 ≤ D ^ 6 := Nat.pow_le_pow_right hD (by norm_num)
  have a1 : D ^ 6 ≤ c ^ 2 * D ^ 6 := Nat.le_mul_of_pos_left _ hc1
  have a2 : c ^ 2 * D ^ 6 ≤ c ^ 2 * D ^ 6 * Y := Nat.le_mul_of_pos_right _ hY
  have a3 : D ^ 6 ≤ c ^ 2 * D ^ 6 * Y := a1.trans a2
  have a4 : c * (c * D) ≤ c ^ 2 * D ^ 6 * Y := by
    have e : c * (c * D) = c ^ 2 * D := by ring
    rw [e]
    exact (Nat.mul_le_mul_left _ (d1.trans (d2.trans (d3.trans d4)))).trans a2
  have a5 : c * D ≤ c * (c * D) := Nat.le_mul_of_pos_left _ hc
  refine ⟨le_trans (Nat.mul_pos hc1 hD6) a2, (d1.trans (d2.trans (d3.trans d4))).trans a3,
    (d2.trans (d3.trans d4)).trans a3, (d3.trans d4).trans a3, a5.trans a4, a4, ?_,
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ d4),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (d2.trans (d3.trans d4)))⟩
  have e : (3 * c + 7) * (c * D) = 3 * (c * (c * D)) + 7 * (c * D) := by ring
  have := a5.trans a4
  omega

section ZXFacts

variable {l : ℕ} (hl : 4095 ≤ l) (L : ℕ)
include hl

omit hl in
/-- The monomials of the budget at the layout `l`. -/
lemma monoXB :
    1 ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧ 2 ^ l ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧
      (2 ^ l) ^ 2 ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧ (2 ^ l) ^ 3 ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧
      C₀ * 2 ^ l ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧
      C₀ * (C₀ * 2 ^ l) ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧
      (3 * C₀ + 7) * (C₀ * 2 ^ l) ≤ 10 * (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) ∧
      C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L ∧
      C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L :=
  monoV6 one_le_C₀ Nat.one_le_two_pow Nat.one_le_two_pow

/-- `2^{10}` widths are below `2^{ZX}`. -/
theorem wid_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) : 2 ^ 10 * (plan l).wid h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := wid_le hl hh
  obtain ⟨-, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The bank sides. -/
theorem Rb_lt_ZX {h : ℕ} (hh : h ≤ kk l) : 2 ^ 10 * ((plan l).sp h).Rb < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := Rb_le hl hh
  obtain ⟨-, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The events of the supplies. -/
theorem nEv_lt_ZX {h : ℕ} (hh : h ≤ kk l) :
    2 ^ 10 * Supply.nEv ((plan l).sp h).q (Hn l h) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := nEv_le hl hh
  obtain ⟨-, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The groups of the supplies. -/
theorem M_lt_ZX (h : ℕ) : 2 ^ 10 * ((plan l).sp h).M < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := M_le hl h
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The square sides and their squares. -/
theorem q_mul_q_lt_ZX (h : ℕ) :
    2 ^ 10 * (((plan l).sp h).q * ((plan l).sp h).q) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := q_mul_q_le hl h
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The square sides. -/
theorem q_lt_ZX (h : ℕ) : 2 ^ 10 * ((plan l).sp h).q < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := q_le hl h
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The triples of the nodes. -/
theorem Hn_lt_ZX (h : ℕ) : 2 ^ 10 * Hn l h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := Hn_le hl h
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The values of the inner labels. -/
theorem two_pow_Lin_lt_ZX (h : ℕ) : 2 ^ 10 * 2 ^ (plan l).Lin h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := two_pow_Lin_le hl h
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The colours of the nodes. -/
theorem two_pow_hcL_lt_ZX (h : ℕ) : 2 ^ 10 * 2 ^ hcL l h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := two_pow_hcL_le hl h
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The intra-group cells. -/
theorem two_pow_jcL_lt_ZX (h : ℕ) : 2 ^ 10 * 2 ^ jcL l h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := two_pow_jcL_le hl h
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The bit sizes `Lin`, `gI`, `kI`, `ah`, `al`, the top height, the grid and leaf exponents and
the phase states per call are all below `ZX l L` (at most `2l + 16`). -/
theorem exps_lt_ZX (h : ℕ) :
    (plan l).Lin h < ZX l L ∧ (plan l).gI h < ZX l L ∧ (plan l).kI h < ZX l L ∧
      (plan l).ah < ZX l L ∧ (plan l).al < ZX l L ∧ (plan l).top < ZX l L ∧
      gridExp l < ZX l L ∧ bexp l < ZX l L ∧ nbOf h < ZX l L ∧ hcL l h + jcL l h + 1 < ZX l L := by
  have h1 := Lin_le hl h
  have h2 := gI_le hl h
  have h3 := kI_le hl h
  have h4 := ah_le hl
  have h5 := al_le hl
  have h6 := top_le hl
  have h7 := gridExp_le hl
  have h8 := bexp_le hl
  have h9 := nbOf_le h
  have h10 := hcL_le hl h
  have h11 := Level.jcL_le hl h
  have h0 := le_ZX l L
  omega

/-- The leaf strings. -/
theorem KL_lt_ZX : 2 ^ 10 * KL l < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := KL_le hl
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The read widths. -/
theorem kr_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) : 2 ^ 10 * (plan l).kr h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := kr_le hl hh
  obtain ⟨-, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The routers. -/
theorem rt_lt_ZX {h : ℕ} (hh : h ≤ kk l) :
    2 ^ 10 * (((plan l).sp h).rt.k * 2 ^ ((plan l).sp h).rt.k) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := rt_le hl hh
  obtain ⟨-, -, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The routing ancillas. -/
theorem ancN_lt_ZX {h : ℕ} (hh : h ≤ kk l) :
    2 ^ 10 * Bank.BatchW.ancN ((plan l).sp h).rt.k ((plan l).sp h).Rb < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := ancN_le hl hh
  obtain ⟨-, -, -, -, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The persistent wires of a program. -/
theorem card_CXh_lt_ZX {h : ℕ} (hh : h ≤ kk l + 2) : 2 ^ 10 * Rk.card (CXh l h) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := card_CXh_le hl hh
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The program work register. -/
theorem concWork_lt_ZX : 2 ^ 10 * Round.concWork l < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := concWork_le hl
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

omit hl in
/-- `2^{L_r + L_c + L_i} ≤ 2 d 2^L` for `L_r + L_c ≤ L` and `L_i ≤ l + 1`. -/
lemma two_pow_lab_le {Lr Lc Li : ℕ} (hLr : Lr + Lc ≤ L) (hLi : Li ≤ l + 1) :
    2 ^ (Lr + Lc + Li) ≤ 2 * 2 ^ l * 2 ^ L := by
  calc 2 ^ (Lr + Lc + Li) ≤ 2 ^ (L + (l + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 * 2 ^ l * 2 ^ L := by rw [pow_add, pow_succ]; ring

/-- **The wires of the calls**: for `L_r + L_c ≤ L` and `L_i ≤ l + 1`. -/
theorem card_CW_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) {Lr Lc Li : ℕ} (hLr : Lr + Lc ≤ L)
    (hLi : Li ≤ l + 1) :
    2 ^ 10 * Rk.card ((plan l).CW h Lr Lc Li (ScX (plan l) h Lr Lc Li)) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := card_CW_le hl hh Lr Lc Li
  have h2 := Nat.mul_le_mul_left (2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5) (two_pow_lab_le L hLr hLi)
  have e : 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * (2 * 2 ^ l * 2 ^ L) =
      2 ^ 9 * (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) := by ring
  unfold XB; omega

/-- **The scratch of the calls**: for `L_r + L_c ≤ L` and `L_i ≤ l + 1`. -/
theorem card_ScX_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) {Lr Lc Li : ℕ} (hLr : Lr + Lc ≤ L)
    (hLi : Li ≤ l + 1) : 2 ^ 10 * Rk.card (ScX (plan l) h Lr Lc Li) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := card_ScX_le hl hh Lr Lc Li
  have h2 := Nat.mul_le_mul_left (2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5) (two_pow_lab_le L hLr hLi)
  have e : 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * (2 * 2 ^ l * 2 ^ L) =
      2 ^ 9 * (C₀ ^ 2 * (2 ^ l) ^ 6 * 2 ^ L) := by ring
  unfold XB; omega

/-- **The temporaries of the root** for a label of `L` bits. -/
theorem card_TWRt_lt_ZX : 2 ^ 10 * Fintype.card (RtSel.TWRt l L) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := card_TWRt_le hl L
  obtain ⟨-, -, -, -, -, -, -, u, -⟩ := monoXB (l := l) L
  have e : 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L = 2 ^ 9 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L) := by
    ring
  unfold XB; omega

/-- **The sizes of the root** for a label of `L` bits. -/
theorem rtN_sz_lt_ZX : 2 ^ 10 * (rtN l L).sz < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := rtN_sz_le hl L
  obtain ⟨-, -, -, -, -, -, -, u, -⟩ := monoXB (l := l) L
  have e : 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L = 2 ^ 9 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L) := by
    ring
  unfold XB; omega

/-- **The gates of the root outside the root call** for a label of `L` bits. -/
theorem rtLen_lt_ZX : 2 ^ 10 * Root.rtLen (rtN l L) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := rtLen_le hl L
  obtain ⟨-, -, -, -, -, -, -, -, u⟩ := monoXB (l := l) L
  have e : 2 ^ 5 * C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L = 2 ^ 5 * (C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L) := by
    ring
  unfold XB; omega

/-- **The numbers handled by a counted child** (`Dsc.cellN`). -/
theorem cellN_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) : 2 ^ 10 * Dsc.cellN (plan l) h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := cellN_le hl hh
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- **The numbers handled by the bank matrices** (`Dsc.bankN`). -/
theorem bankN_lt_ZX {h : ℕ} (hh : h ≤ kk l) : 2 ^ 10 * Dsc.bankN (plan l) h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := bankN_le hl hh
  obtain ⟨-, -, u, -, v, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- **The size condition of the annotation** (`Dsc.sizeN`). -/
theorem sizeN_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) : 2 ^ 10 * Dsc.sizeN (plan l) h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := sizeN_le hl hh
  obtain ⟨-, -, u, -, v, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- **The nodes of a description** (`Dsc.nodes`). -/
theorem nodes_lt_ZX {h : ℕ} (hh : h ≤ kk l + 1) : 2 ^ 10 * Dsc.nodes l h < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := nodes_le hl hh
  obtain ⟨-, -, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The numbers of invocations at the depths `j ≤ k`. -/
theorem EE_lt_ZX {j : ℕ} (hj : j ≤ kk l) : 2 ^ 10 * EE l j < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := EE_le hl hj
  obtain ⟨-, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

/-- The number of leaf-level calls. -/
theorem EE_leaf_lt_ZX : 2 ^ 10 * EE l (kk l + 1) < 2 ^ ZX l L := by
  refine lt_ZX_of_le_XB ?_
  have h1 := EE_leaf_le hl
  obtain ⟨-, -, u, -⟩ := monoXB (l := l) L
  unfold XB; omega

end ZXFacts

/-- **The size condition of the root**, for the returned circuit: `sz < 2^{ZX}` at `l = lN N`
and `L = kOf p + 1`. -/
theorem selN_sz_lt_ZX (N p : ℕ) :
    2 ^ 10 * (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.sz <
      2 ^ ZX (Algo.X.lN N) (Upper.kOf p + 1) :=
  rtN_sz_lt_ZX (Algo.hlN N) (Upper.kOf p + 1)

/-- **The gates of the root of the returned circuit outside the root call**. -/
theorem selN_rtLen_lt_ZX (N p : ℕ) :
    2 ^ 10 * Root.rtLen (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt <
      2 ^ ZX (Algo.X.lN N) (Upper.kOf p + 1) :=
  rtLen_lt_ZX (Algo.hlN N) (Upper.kOf p + 1)

/-- **The numbers of the selection circuit of the returned circuit**:
`q + 2 w + 3 k + t + 16 < 2^{ZX}` (the hypothesis of `Root.callP_cost_le`). -/
theorem selN_sum_lt_ZX (N p : ℕ) :
    2 ^ 10 * (Upper.qOf N + 2 * Round.concWork (Algo.X.lN N) + 3 * Upper.kOf p +
        Fintype.card (RtSel.TWRt (Algo.X.lN N) (Upper.kOf p + 1)) + 16) <
      2 ^ ZX (Algo.X.lN N) (Upper.kOf p + 1) := by
  refine lt_ZX_of_le_XB ?_
  have h1 := selN_sum_le N p
  obtain ⟨-, -, -, -, -, -, -, u, -⟩ := monoXB (l := Algo.X.lN N) (Upper.kOf p + 1)
  have e : 2 ^ 10 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1) =
      2 ^ 10 * (C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1)) := by ring
  unfold XB; omega

end Crude

end Gen

end Graded
