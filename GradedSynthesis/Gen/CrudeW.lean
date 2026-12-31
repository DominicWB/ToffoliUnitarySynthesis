import GradedSynthesis.Gen.Crude

/-!
# Crude bounds of the wires of the emitted description (Theorem 2.2)

The wires of the calls of the recursion (Section 7) at the layout `l` (`4095 ≤ l`, `d = 2^l`), with
the explicit scratch `ScX` (Section 8), and the sizes of the root (Section 7.5), bounded by powers
of `d` with the constant `C₀` of `Gen/Crude.lean`:

* `gro l h`: the internal label bits `Σ_{g < h} (Lin (g + 1) + 1)` added by the calls from height
  `h` down to the leaves; `gro_le`: at most `l + 1` (it is `1 + I_k` from the root, Eq. (215));
* `locW_le'`, `leafWn_le'`: the local wires of an invocation and the wires of a leaf-level call are
  at most `2^7 C₀² d³ 2^{L_r + L_c + L_i}`; `Wn_le_gro`: the wire bound `Wn` of the cost recursion,
  unrolled, is at most `(h + 1) 2^7 C₀² d³ 2^{L_r + L_c + L_i + gro h}`;
* `card_CW_le`, `card_ScX_le`: the wires and the scratch of a call at height `h ≤ k + 1` are at most
  `2^8 C₀² d⁵ 2^{L_r + L_c + L_i}` (the indicators of the outer label and the read words have
  `2^{L_r} 2^{L_i}` and `2^{L_c}` times width wires); `card_CXh_le`, `concWork_le`: the persistent
  wires of a program and the program work register are at most `d`; `card_TWRt_le`: the
  temporaries of the root are at most `2^9 C₀² d⁵ 2^L`;
* `rtN l L`: the sizes of the root (`Root.RtN.of`); `rtN_sz_le`, `rtLen_le`: the size condition of
  the root and its gates outside the root call; `sel_sum_le`: the numbers of the selection circuit;
  `selN_fields`, `selN_sz_le`, `selN_rtLen_le`, `selN_sum_le`: the sizes of the returned circuit,
  `Root.SelN.of (qOf N) (kOf p)`, at the layout `lN N` and the label width `kOf p + 1`.
-/

open Finset

namespace Graded

namespace Gen

namespace Crude

open Graded.Level Graded.Level.Pub Graded.Round Graded.Depth

/-! ### The label growth below a height -/

/-- **The label growth below height `h`**: `Σ_{g < h} (Lin (g + 1) + 1)`, the internal label bits
added by the calls from height `h` down to the leaves (`Lch`). -/
noncomputable def gro (l h : ℕ) : ℕ := ∑ g ∈ range h, dLab (plan l) g

@[simp] lemma gro_zero (l : ℕ) : gro l 0 = 0 := by simp [gro]

lemma gro_succ (l h : ℕ) : gro l (h + 1) = gro l h + dLab (plan l) h := sum_range_succ _ _

/-- The labels of the unrolled recursion as sums. -/
lemma unL_eq_sum (δ : ℕ → ℕ) (K L₀ : ℕ) : ∀ j, unL δ K L₀ j = L₀ + ∑ i ∈ range j, δ (K - i)
  | 0 => by simp [unL]
  | j + 1 => by
    rw [sum_range_succ, ← add_assoc, ← unL_eq_sum δ K L₀ j]
    rfl

section Gro

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The label growth from the root: `1 + I_k` (`unL_plan`). -/
lemma gro_top : gro l (kk l + 1) = 1 + II l (kk l) := by
  have h1 := unL_plan hl (kk l) le_rfl
  rw [unL_eq_sum, zero_add] at h1
  rw [← h1]
  unfold gro
  calc ∑ g ∈ range (kk l + 1), dLab (plan l) g
      = ∑ j ∈ range (kk l + 1), dLab (plan l) (kk l + 1 - 1 - j) := (sum_range_reflect _ _).symm
    _ = ∑ i ∈ range (kk l + 1), dLab (plan l) (kk l - i) := sum_congr rfl fun i _ => by
        rw [show kk l + 1 - 1 - i = kk l - i by omega]

/-- **The label growth is at most `l + 1`** below every height `h ≤ k + 1`. -/
theorem gro_le {h : ℕ} (hh : h ≤ kk l + 1) : gro l h ≤ l + 1 := by
  have h1 : gro l h ≤ gro l (kk l + 1) := sum_le_sum_of_subset (range_subset_range.2 hh)
  have h2 := gro_top hl
  have h3 := CallRec.II_le_l hl (le_refl (kk l))
  omega

end Gro

/-! ### The wires -/

/-- The monomials of the local wires against `U = c² D³ X`, for `c, D, X ≥ 1`. -/
lemma monoU {c D X : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D) (hX : 1 ≤ X) :
    1 ≤ c ^ 2 * D ^ 3 * X ∧ X ≤ c ^ 2 * D ^ 3 * X ∧ D ≤ c ^ 2 * D ^ 3 * X ∧
      D ^ 2 ≤ c ^ 2 * D ^ 3 * X ∧ D ^ 3 ≤ c ^ 2 * D ^ 3 * X ∧ c * D ≤ c ^ 2 * D ^ 3 * X ∧
      X * (3 * (c * D)) ≤ 3 * (c ^ 2 * D ^ 3 * X) ∧ X * (2 * D ^ 2) ≤ 2 * (c ^ 2 * D ^ 3 * X) ∧
      X * D ≤ c ^ 2 * D ^ 3 * X ∧ (3 * c + 7) * (c * D) ≤ 10 * (c ^ 2 * D ^ 3 * X) := by
  have hc2 : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
  have hD3 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right hD (by norm_num)
  have hc1 : 0 < c ^ 2 := pow_pos hc 2
  have hD1 : 0 < D ^ 3 := pow_pos hD 3
  have a1 : D ^ 3 ≤ c ^ 2 * D ^ 3 := Nat.le_mul_of_pos_left _ hc1
  have a2 : c ^ 2 * D ^ 3 ≤ c ^ 2 * D ^ 3 * X := Nat.le_mul_of_pos_right _ hX
  have a3 : X ≤ c ^ 2 * D ^ 3 * X := Nat.le_mul_of_pos_left _ (Nat.mul_pos hc1 hD1)
  have a4 : c * D ≤ c ^ 2 * D ^ 3 := Nat.mul_le_mul hc2 (hD2.trans hD3)
  have a5 : c * D * X ≤ c ^ 2 * D ^ 3 * X := Nat.mul_le_mul_right _ a4
  have a6 : D ^ 2 * X ≤ c ^ 2 * D ^ 3 * X :=
    Nat.mul_le_mul_right _ (hD3.trans a1)
  have a7 : D * X ≤ c ^ 2 * D ^ 3 * X :=
    Nat.mul_le_mul_right _ ((hD2.trans hD3).trans a1)
  have a8 : c * (c * D) ≤ c ^ 2 * D ^ 3 * X := by
    have : c * (c * D) = c ^ 2 * D := by ring
    rw [this]
    exact (Nat.mul_le_mul_left _ (hD2.trans hD3)).trans a2
  refine ⟨le_trans (Nat.mul_pos hc1 hD1) a2, a3, ?_, ?_, a1.trans a2, a4.trans a2, ?_, ?_, ?_, ?_⟩
  · exact (hD2.trans hD3).trans (a1.trans a2)
  · exact hD3.trans (a1.trans a2)
  · have e : X * (3 * (c * D)) = 3 * (c * D * X) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ a5
  · have e : X * (2 * D ^ 2) = 2 * (D ^ 2 * X) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ a6
  · have e : X * D = D * X := Nat.mul_comm X D
    rw [e]; exact a7
  · have e : (3 * c + 7) * (c * D) = 3 * (c * (c * D)) + 7 * (c * D) := by ring
    have h1 := a4.trans a2
    omega

section Wires

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The persistent wires of a program**: `|CXh l h| ≤ d` for `h ≤ k + 2`. -/
theorem card_CXh_le {h : ℕ} (hh : h ≤ kk l + 2) : Rk.card (CXh l h) ≤ 2 ^ l := by
  rw [Rk.card_eq_fintypeCard]
  exact (Level.card_CXh_le hl hh).trans (sq_le_d hl)

/-- **The program work register**: `concWork l ≤ d`. -/
theorem concWork_le : Round.concWork l ≤ 2 ^ l := by
  rw [Round.concWork, if_pos hl]
  have h1 := card_WW4_le (gridExp l) (hcL l) (jcL l) (a := l + 9) (b := l) (Level.hcL_le hl)
    (Level.jcL_le hl) (kk l + 1)
  have h2 := Algo.gridExp_le hl
  have h3 := Algo.kk_le hl
  have h4 := sq_le_d hl
  have h5 : (kk l + 1) * (10 + 2 * (l + 9) + l) ≤ l * (3 * l + 28) :=
    Nat.mul_le_mul h3 (by omega)
  show Fintype.card (WW4 (gridExp l) (hcL l) (jcL l) (kk l + 1)) ≤ 2 ^ l
  nlinarith

omit hl in
/-- `2^{Lch} = 2 · 2^{L_i} 2^{Lin (h + 1)}`. -/
lemma two_pow_Lch (h Li : ℕ) :
    2 ^ Lch (plan l) h Li = 2 ^ Li * (2 * 2 ^ (plan l).Lin (h + 1)) := by
  show 2 ^ (Li + (plan l).Lin (h + 1) + 1) = _
  rw [pow_succ, pow_add]
  ring

/-- **The local wires of an invocation** at height `h + 1 ≤ k + 1`:
`locW ≤ 2^7 C₀² d³ 2^{L_r + L_c + L_i}`. -/
theorem locW_le' {h : ℕ} (hh : h ≤ kk l) (Lr Lc Li : ℕ) :
    locW (plan l) h Lr Lc Li ≤ 2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3) * 2 ^ (Lr + Lc + Li) := by
  obtain ⟨u0, uX, uD, uD2, -, ucD, ucDX, uXD2, uXD, uc2⟩ :=
    monoU (c := C₀) (D := 2 ^ l) (X := 2 ^ (Lr + Lc + Li)) one_le_C₀ Nat.one_le_two_pow
      Nat.one_le_two_pow
  have f1 : Lr + Lc + Li ≤ 2 ^ (Lr + Lc + Li) := Nat.lt_two_pow_self.le
  have f2 : 2 ^ Lr ≤ 2 ^ (Lr + Lc + Li) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f3 : 2 ^ Lc ≤ 2 ^ (Lr + Lc + Li) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f4 : 2 ^ Lr * 2 ^ Li ≤ 2 ^ (Lr + Lc + Li) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have f5 := kr_le hl (h := h + 1) (by omega)
  have f6 := kr_le hl (h := h) (by omega)
  have f7 : 2 ^ Lc * (plan l).kr (h + 1) ≤ 2 ^ (Lr + Lc + Li) * (3 * (C₀ * 2 ^ l)) :=
    Nat.mul_le_mul f3 f5
  have f8 : 2 ^ Lc * (plan l).kr h ≤ 2 ^ (Lr + Lc + Li) * (3 * (C₀ * 2 ^ l)) :=
    Nat.mul_le_mul f3 f6
  have f9 := Lin_le hl (h + 1)
  have f10 := Level.card_CXh_le hl (h := h + 1) (by omega)
  have f11 := wid_le hl (h := h + 1) (by omega)
  have f12 : 2 ^ Lch (plan l) h Li ≤ 2 ^ (Lr + Lc + Li) * (2 * (2 ^ l) ^ 2) := by
    rw [two_pow_Lch]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.mul_le_mul_left 2 (two_pow_Lin_le hl _))
  have f13 : 2 ^ Lr * 2 ^ Lch (plan l) h Li ≤ 2 ^ (Lr + Lc + Li) * (2 * (2 ^ l) ^ 2) := by
    rw [two_pow_Lch, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.mul_le_mul_left 2 (two_pow_Lin_le hl _))
  have f14 := rS_le_cube hl h hh
  have f15 : 2 ^ Lc * rS l h ≤ 2 ^ (Lr + Lc + Li) * 2 ^ l :=
    Nat.mul_le_mul f3 (f14.trans (cube_le_d hl))
  have f16 := card_SwT_le hl hh
  have f17 := card_SupS_le (plan l) h
  have f18 := M_le hl h
  have f19 := q_mul_q_le hl h
  have f20 := ancN_le hl hh
  have f21 := card_TsA_le hl (h := h) (by omega)
  have f22 := card_PieceR_le hl (h := h) (by omega)
  have p1 := sq_le_d hl
  have p2 := cube_le_d hl
  have p3 := lin_le_d hl
  have e : 2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3) * 2 ^ (Lr + Lc + Li) =
      2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3 * 2 ^ (Lr + Lc + Li)) := by ring
  rw [e]
  unfold locW
  omega

/-- **The wires of a leaf-level call**: `leafWn ≤ 2^7 C₀² d³ 2^{L_r + L_c + L_i}`. -/
theorem leafWn_le' (Lr Lc Li : ℕ) :
    leafWn (plan l) Lr Lc Li ≤ 2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3) * 2 ^ (Lr + Lc + Li) := by
  obtain ⟨u0, uX, uD, uD2, uD3, ucD, ucDX, -, -, -⟩ :=
    monoU (c := C₀) (D := 2 ^ l) (X := 2 ^ (Lr + Lc + Li)) one_le_C₀ Nat.one_le_two_pow
      Nat.one_le_two_pow
  have f1 : Lr + Lc + Li ≤ 2 ^ (Lr + Lc + Li) := Nat.lt_two_pow_self.le
  have f2 : 2 ^ Lr ≤ 2 ^ (Lr + Lc + Li) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f3 : 2 ^ Lc ≤ 2 ^ (Lr + Lc + Li) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f4 : 2 ^ Lr * 2 ^ Li ≤ 2 ^ (Lr + Lc + Li) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have f5 := kr_le hl (h := 0) (by omega)
  have f7 : 2 ^ Lc * (plan l).kr 0 ≤ 2 ^ (Lr + Lc + Li) * (3 * (C₀ * 2 ^ l)) :=
    Nat.mul_le_mul f3 f5
  have f8 : (plan l).ah + (plan l).al ≤ 2 * l := Lin_le hl 0
  have f10 := Algo.gridExp_le hl
  have f11 := bexp_le_l hl
  have f12 := wid_le hl (h := 0) (by omega)
  have f13 := KL_le hl
  have f14 := (tL_le hl).trans (pow11_le_d hl)
  have f15 : 2 ^ (plan l).al ≤ (plan l).wid 0 := by
    rw [plan_al hl, plan_wid_zero hl]
    exact (Nat.le_mul_of_pos_right _ (KL_pos l)).trans (le_max_right _ _)
  have p3 := lin_le_d hl
  have e : 2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3) * 2 ^ (Lr + Lc + Li) =
      2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3 * 2 ^ (Lr + Lc + Li)) := by ring
  rw [e]
  unfold leafWn
  omega

omit hl in
lemma step_aux {a b B X Y n : ℕ} (ha : a ≤ B * X) (hb : b ≤ (n + 1) * B * Y) (hXY : X ≤ Y) :
    a + b ≤ (n + 1 + 1) * B * Y := by
  have h1 : B * X ≤ B * Y := Nat.mul_le_mul_left _ hXY
  have e : (n + 1 + 1) * B * Y = (n + 1) * B * Y + B * Y := by ring
  omega

/-- **The wire bound of a call, unrolled** (`Wn`, Section 7.4): at height `h ≤ k + 1`,
`Wn ≤ (h + 1) · 2^7 C₀² d³ · 2^{L_r + L_c + L_i + gro h}`. -/
theorem Wn_le_gro (Lr Lc : ℕ) : ∀ h, h ≤ kk l + 1 → ∀ Li,
    Wn (plan l) h Lr Lc Li ≤
      (h + 1) * (2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3)) * 2 ^ (Lr + Lc + Li + gro l h)
  | 0, _, Li => by
    have e : (0 + 1) * (2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3)) * 2 ^ (Lr + Lc + Li + gro l 0) =
        2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3) * 2 ^ (Lr + Lc + Li) := by rw [gro_zero]; ring
    rw [e]
    exact leafWn_le' hl Lr Lc Li
  | h + 1, hh, Li => by
    rw [Wn_succ]
    have h1 := locW_le' hl (h := h) (by omega) Lr Lc Li
    have h2 := Wn_le_gro Lr Lc h (by omega) (Lch (plan l) h Li)
    have e : Lr + Lc + Lch (plan l) h Li + gro l h = Lr + Lc + Li + gro l (h + 1) := by
      rw [gro_succ]
      show Lr + Lc + (Li + (plan l).Lin (h + 1) + 1) + gro l h =
        Lr + Lc + Li + (gro l h + ((plan l).Lin (h + 1) + 1))
      omega
    rw [e] at h2
    have h3 : 2 ^ (Lr + Lc + Li) ≤ 2 ^ (Lr + Lc + Li + gro l (h + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact step_aux h1 h2 h3

/-- **The wires of a call at height `h ≤ k + 1`** (the canonical wires with the explicit scratch
`ScX`): `|CW| ≤ 2^8 C₀² d⁵ 2^{L_r + L_c + L_i}`. -/
theorem card_CW_le {h : ℕ} (hh : h ≤ kk l + 1) (Lr Lc Li : ℕ) :
    Rk.card ((plan l).CW h Lr Lc Li (ScX (plan l) h Lr Lc Li)) ≤
      2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (Lr + Lc + Li) := by
  rw [Rk.card_eq_fintypeCard]
  have h1 := card_CWX_le (plan l) h Lr Lc Li
  have h2 := Wn_le_gro hl Lr Lc h hh Li
  have h3 := gro_le hl hh
  have h4 : h + 1 ≤ 2 ^ l := by have := Algo.kk_le hl; have := Algo.lt_D hl; omega
  have h5 : 2 ^ (Lr + Lc + Li + gro l h) ≤ 2 * 2 ^ l * 2 ^ (Lr + Lc + Li) := by
    calc 2 ^ (Lr + Lc + Li + gro l h) ≤ 2 ^ (Lr + Lc + Li + (l + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 * 2 ^ l * 2 ^ (Lr + Lc + Li) := by rw [pow_add, pow_succ]; ring
  calc Fintype.card ((plan l).CW h Lr Lc Li (ScX (plan l) h Lr Lc Li))
      ≤ (h + 1) * (2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3)) * 2 ^ (Lr + Lc + Li + gro l h) := h1.trans h2
    _ ≤ 2 ^ l * (2 ^ 7 * (C₀ ^ 2 * (2 ^ l) ^ 3)) * (2 * 2 ^ l * 2 ^ (Lr + Lc + Li)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) h5
    _ = 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (Lr + Lc + Li) := by ring

/-- **The scratch of a call at height `h ≤ k + 1`**: `|ScX| ≤ 2^8 C₀² d⁵ 2^{L_r + L_c + L_i}`. -/
theorem card_ScX_le {h : ℕ} (hh : h ≤ kk l + 1) (Lr Lc Li : ℕ) :
    Rk.card (ScX (plan l) h Lr Lc Li) ≤ 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (Lr + Lc + Li) := by
  refine le_trans ?_ (card_CW_le hl hh Lr Lc Li)
  rw [Rk.card_eq_fintypeCard, Rk.card_eq_fintypeCard]
  exact Fintype.card_le_of_injective
    (fun s => (CallW.sc s : (plan l).CW h Lr Lc Li (ScX (plan l) h Lr Lc Li)))
    (fun a b hab => by simpa [CallW.sc] using hab)

/-- **The temporaries of the root** for a label of `L` bits: `|TW| ≤ 2^9 C₀² d⁵ 2^L`. -/
theorem card_TWRt_le (L : ℕ) :
    Fintype.card (RtSel.TWRt l L) ≤ 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := by
  have h1 : Fintype.card (RtSel.TWRt l L) ≤ Fintype.card (RtSel.AW (plan l) (kk l + 1)
      (L - L / 2) (L / 2) (RtSel.ScRt l L)) :=
    Fintype.card_le_of_injective Sum.inr Sum.inr_injective
  rw [RtSel.card_AW] at h1
  have h2 : Fintype.card ((plan l).CW (kk l + 1) (L - L / 2) (L / 2) 0 (RtSel.ScRt l L)) ≤
      2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := by
    have h := card_CW_le hl (h := kk l + 1) le_rfl (L - L / 2) (L / 2) 0
    rw [Rk.card_eq_fintypeCard, show L - L / 2 + L / 2 + 0 = L by omega] at h
    exact h
  have h3 := wid_le hl (h := kk l + 1) le_rfl
  have h6 : 2 ^ (L - L / 2) * (plan l).wid (kk l + 1) ≤ 2 ^ L * (C₀ * 2 ^ l) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) h3
  have h7 : 2 ^ (L / 2) * (plan l).wid (kk l + 1) ≤ 2 ^ L * (C₀ * 2 ^ l) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) h3
  have h8 : 2 ^ L * (C₀ * 2 ^ l) ≤ C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := by
    have h : C₀ * 2 ^ l ≤ C₀ ^ 2 * (2 ^ l) ^ 5 :=
      Nat.mul_le_mul (Nat.le_self_pow (by norm_num) C₀) (Nat.le_self_pow (by norm_num) _)
    calc 2 ^ L * (C₀ * 2 ^ l) = C₀ * 2 ^ l * 2 ^ L := Nat.mul_comm _ _
      _ ≤ C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := Nat.mul_le_mul_right _ h
  have h9 : 0 < C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L :=
    Nat.mul_pos (Nat.mul_pos (pow_pos one_le_C₀ 2) (pow_pos (Nat.two_pow_pos l) 5))
      (Nat.two_pow_pos L)
  have e1 : 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L =
      2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L + 2 ^ 8 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L) := by ring
  omega

end Wires

/-! ### The sizes of the root and of the selection circuit -/

/-- **The sizes of the root** at the layout `l` for a label of `L` bits, as in `Root.SelN.of`. -/
noncomputable abbrev rtN (l L : ℕ) : Root.RtN :=
  Root.RtN.of (plan l) (kk l + 1) (L - L / 2) (L / 2) (RtSel.ScRt l L)

/-- The sizes of the root of the selection circuit are `rtN`. -/
lemma selN_rt (q k : ℕ) : (Root.SelN.of q k).rt = rtN (Fintype.card (Fin q)) (k + 1) := rfl

lemma rtN_Lr_add_Lc (l L : ℕ) : (rtN l L).Lr + (rtN l L).Lc = L := by
  show L - L / 2 + L / 2 = L
  omega

lemma rtN_nb (l L : ℕ) : (rtN l L).nb = 1 := rfl

/-- The monomials of the root sizes against `V = c² D⁵ Y`, for `c, D, Y ≥ 1`. -/
lemma monoV5 {c D Y : ℕ} (hc : 1 ≤ c) (hD : 1 ≤ D) (hY : 1 ≤ Y) :
    1 ≤ c ^ 2 * D ^ 5 * Y ∧ Y ≤ c ^ 2 * D ^ 5 * Y ∧ D ≤ c ^ 2 * D ^ 5 * Y ∧
      c * D ≤ c ^ 2 * D ^ 5 * Y ∧ Y * (c * D) ≤ c ^ 2 * D ^ 5 * Y := by
  have hc2 : c ≤ c ^ 2 := Nat.le_self_pow (by norm_num) c
  have hD5 : D ≤ D ^ 5 := Nat.le_self_pow (by norm_num) D
  have hc1 : 0 < c ^ 2 := pow_pos hc 2
  have hD1 : 0 < D ^ 5 := pow_pos hD 5
  have a1 : c * D ≤ c ^ 2 * D ^ 5 := Nat.mul_le_mul hc2 hD5
  have a2 : c ^ 2 * D ^ 5 ≤ c ^ 2 * D ^ 5 * Y := Nat.le_mul_of_pos_right _ hY
  have a3 : D ≤ c ^ 2 * D ^ 5 := hD5.trans (Nat.le_mul_of_pos_left _ hc1)
  refine ⟨le_trans (Nat.mul_pos hc1 hD1) a2, Nat.le_mul_of_pos_left _ (Nat.mul_pos hc1 hD1),
    a3.trans a2, a1.trans a2, ?_⟩
  calc Y * (c * D) = c * D * Y := Nat.mul_comm _ _
    _ ≤ c ^ 2 * D ^ 5 * Y := Nat.mul_le_mul_right _ a1

section Root

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- The width of the root phase state: `w ≤ C₀ d`. -/
theorem rtN_w_le (L : ℕ) : (rtN l L).w ≤ C₀ * 2 ^ l := wid_le hl le_rfl

/-- The root call has no inner label. -/
theorem rtN_nLi (L : ℕ) : (rtN l L).nLi = 0 := plan_Lin_top hl

/-- The persistent wires of a program at the root: `|CXh| ≤ d`. -/
theorem rtN_nCX_le (L : ℕ) : (rtN l L).nCX ≤ 2 ^ l := card_CXh_le hl (by omega)

/-- The scratch of the root call: `|Sc| ≤ 2^8 C₀² d⁵ 2^L`. -/
theorem rtN_nSc_le (L : ℕ) : (rtN l L).nSc ≤ 2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := by
  have h := card_ScX_le hl (h := kk l + 1) le_rfl (L - L / 2) (L / 2) 0
  rw [show L - L / 2 + L / 2 + 0 = L by omega] at h
  exact h

/-- **The number of wires of the root and of resource registers**: `sz ≤ 2^9 C₀² d⁵ 2^L`. -/
theorem rtN_sz_le (L : ℕ) : (rtN l L).sz ≤ 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L := by
  rw [Root.RtN.sz_eq]
  have hL := rtN_Lr_add_Lc l L
  have hr : 2 ^ (rtN l L).Lr ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 2 ^ (rtN l L).Lc ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw := rtN_w_le hl L
  have hcx := rtN_nCX_le hl L
  have hli := rtN_nLi hl L
  have hnb := rtN_nb l L
  have hsc := rtN_nSc_le hl L
  have hL2 : L < 2 ^ L := Nat.lt_two_pow_self
  have p1 : 2 ^ (rtN l L).Lc * ((rtN l L).w + (rtN l L).w + 1) ≤
      2 ^ L * (C₀ * 2 ^ l) + 2 ^ L * (C₀ * 2 ^ l) + 2 ^ L := by
    have := Nat.mul_le_mul hc (show (rtN l L).w + (rtN l L).w + 1 ≤
      C₀ * 2 ^ l + C₀ * 2 ^ l + 1 by omega)
    calc _ ≤ 2 ^ L * (C₀ * 2 ^ l + C₀ * 2 ^ l + 1) := this
      _ = _ := by ring
  have p2 : 2 ^ (rtN l L).Lr * (rtN l L).w ≤ 2 ^ L * (C₀ * 2 ^ l) := Nat.mul_le_mul hr hw
  have p3 : 2 ^ (rtN l L).Lc * (rtN l L).w ≤ 2 ^ L * (C₀ * 2 ^ l) := Nat.mul_le_mul hc hw
  obtain ⟨u0, uY, uD, ucD, uYcD⟩ := monoV5 (c := C₀) (D := 2 ^ l) (Y := 2 ^ L) one_le_C₀
    Nat.one_le_two_pow Nat.one_le_two_pow
  have e1 : 2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L =
      2 ^ 8 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L + 2 ^ 8 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ L) := by ring
  rw [hli, hnb]
  omega

/-- **The gates of the root outside the root call**: `rtLen ≤ 2^5 C₀² d² 2^L`. -/
theorem rtLen_le (L : ℕ) : Root.rtLen (rtN l L) ≤ 2 ^ 5 * C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L := by
  unfold Root.rtLen
  have hL := rtN_Lr_add_Lc l L
  have hr : 2 ^ (rtN l L).Lr ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 2 ^ (rtN l L).Lc ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr1 : 2 ^ ((rtN l L).Lr + 1) ≤ 2 * 2 ^ L := by rw [pow_succ]; omega
  have hc1 : 2 ^ ((rtN l L).Lc + 1) ≤ 2 * 2 ^ L := by rw [pow_succ]; omega
  have hw := rtN_w_le hl L
  have p2 : 2 ^ (rtN l L).Lr * (rtN l L).w ≤ 2 ^ L * (C₀ * 2 ^ l) := Nat.mul_le_mul hr hw
  have p3 : 2 ^ (rtN l L).Lc * (rtN l L).w ≤ 2 ^ L * (C₀ * 2 ^ l) := Nat.mul_le_mul hc hw
  have p4 : 2 ^ (rtN l L).Lr * (rtN l L).w * (2 ^ (rtN l L).Lc * (rtN l L).w) ≤
      C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L := by
    have e : 2 ^ (rtN l L).Lr * (rtN l L).w * (2 ^ (rtN l L).Lc * (rtN l L).w) =
        2 ^ ((rtN l L).Lr + (rtN l L).Lc) * ((rtN l L).w * (rtN l L).w) := by ring
    rw [e, hL]
    calc 2 ^ L * ((rtN l L).w * (rtN l L).w) ≤ 2 ^ L * ((C₀ * 2 ^ l) * (C₀ * 2 ^ l)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hw)
      _ = C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L := by ring
  have q1 : 2 ^ L ≤ C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos one_le_C₀ 2) (pow_pos (Nat.two_pow_pos l) 2))
  have q2 : 2 ^ L * (C₀ * 2 ^ l) ≤ C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L := by
    calc 2 ^ L * (C₀ * 2 ^ l) = C₀ * 2 ^ l * 2 ^ L := Nat.mul_comm _ _
      _ ≤ C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.le_self_pow (by norm_num) C₀) (Nat.le_self_pow (by norm_num) _))
  have q3 : C₀ * 2 ^ l ≤ 2 ^ L * (C₀ * 2 ^ l) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos L)
  have e1 : 2 ^ 5 * C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L = 2 ^ 5 * (C₀ ^ 2 * (2 ^ l) ^ 2 * 2 ^ L) := by
    ring
  rw [e1]
  omega

/-- **The numbers of the selection circuit** (`Root.selNumR`): `q + 2 w + 3 k + t + 16 ≤
2^{10} C₀² d⁵ 2^{k+1}` for `q ≤ d` data wires, the work register `w` and the temporaries `t`. -/
theorem sel_sum_le {q : ℕ} (hq : q ≤ 2 ^ l) (k : ℕ) :
    q + 2 * Round.concWork l + 3 * k + Fintype.card (RtSel.TWRt l (k + 1)) + 16 ≤
      2 ^ 10 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (k + 1) := by
  have h1 := concWork_le hl
  have h2 := card_TWRt_le hl (k + 1)
  have h3 : k < 2 ^ (k + 1) := lt_trans Nat.lt_two_pow_self
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
  obtain ⟨u0, uY, uD, -, -⟩ := monoV5 (c := C₀) (D := 2 ^ l) (Y := 2 ^ (k + 1)) one_le_C₀
    Nat.one_le_two_pow Nat.one_le_two_pow
  have e1 : 2 ^ 10 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (k + 1) =
      2 ^ 9 * C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (k + 1) +
        2 ^ 9 * (C₀ ^ 2 * (2 ^ l) ^ 5 * 2 ^ (k + 1)) := by ring
  omega

end Root

/-- **The sizes of the root of the returned circuit** (`Root.SelN.of (qOf N) (kOf p)`):
`sz ≤ 2^9 C₀² d⁵ 2^{kOf p + 1}` at the layout `d = 2^{lN N}`. -/
theorem selN_sz_le (N p : ℕ) :
    (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.sz ≤
      2 ^ 9 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1) :=
  rtN_sz_le (Algo.hlN N) (Upper.kOf p + 1)

/-- **The gates of the root of the returned circuit outside the root call**. -/
theorem selN_rtLen_le (N p : ℕ) :
    Root.rtLen (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt ≤
      2 ^ 5 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 2 * 2 ^ (Upper.kOf p + 1) :=
  rtLen_le (Algo.hlN N) (Upper.kOf p + 1)

/-- **The numbers of the selection circuit of the returned circuit** (the hypothesis of
`Root.selNumR_cost_le` and `Root.callP_cost_le`). -/
theorem selN_sum_le (N p : ℕ) :
    Upper.qOf N + 2 * Round.concWork (Algo.X.lN N) + 3 * Upper.kOf p +
        Fintype.card (RtSel.TWRt (Algo.X.lN N) (Upper.kOf p + 1)) + 16 ≤
      2 ^ 10 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1) := by
  have hq : Upper.qOf N ≤ 2 ^ Algo.X.lN N := by
    rw [lN_eq]; exact Nat.lt_two_pow_self.le
  exact sel_sum_le (Algo.hlN N) hq (Upper.kOf p)

/-- The fields of `Root.SelN.of (qOf N) (kOf p)`: the data wires, the label width, the work
register, the temporaries and the label widths of the root. -/
theorem selN_fields (N p : ℕ) :
    (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).q = Upper.qOf N ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).k = Upper.kOf p ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).nW ≤ 2 ^ Algo.X.lN N ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).t ≤
        2 ^ 9 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1) ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.Lr +
        (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.Lc = Upper.kOf p + 1 ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.w ≤ C₀ * 2 ^ Algo.X.lN N ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.nLi = 0 ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.nCX ≤ 2 ^ Algo.X.lN N ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.nb = 1 ∧
      (Root.SelN.of (Upper.qOf N) (Upper.kOf p)).rt.nSc ≤
        2 ^ 8 * C₀ ^ 2 * (2 ^ Algo.X.lN N) ^ 5 * 2 ^ (Upper.kOf p + 1) :=
  ⟨rfl, rfl, concWork_le (Algo.hlN N), card_TWRt_le (Algo.hlN N) _,
    rtN_Lr_add_Lc _ _, rtN_w_le (Algo.hlN N) _, rtN_nLi (Algo.hlN N) _,
    rtN_nCX_le (Algo.hlN N) _, rfl, rtN_nSc_le (Algo.hlN N) _⟩

end Crude

end Gen

end Graded
