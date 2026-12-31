import GradedSynthesis.Round.Tail
import GradedSynthesis.Sec4.Scales

/-!
# The rounding estimate for the schedule of Section 5.3

For `d = 2^l` with `l ≥ 4095` (`n = 1 + l ≥ 4096`):

* `shp l`: the shape of the recursion: leaf dimension `b = 2^{bexp l}` and splitting ratio
  `R_h = D_{k-h} = 2^{u_{k-h}}` at height `h + 1`, so that a node at height `h + 1` sits at depth
  `j = k - h` and the root at height `k + 1` (`dim_shp`: `z = 2^{zexp}`, and `d` at the root).
* `cbS`, `alS`, `lamS`, `aS`, `tS`: the colour bits `log s_j`, `α_j`, `λ`, `a` and `t` of
  Eqs. (94), (98)–(99), (113) and (127) in height form; `scales`: they satisfy `Scales`
  (Sections 5.1–5.3).
* `Bal`: the operator part (92) of the balancing test at every internal node; `fixed_of_bal`:
  the operator envelopes (100) follow for unitary bases from it and `‖A‖ ≤ c` at the root.
* `fl_schedule`: the union bound over all internal nodes is at most `1/2`
  (`(k+1) d² e^{-d^{51/100}} ≤ 1/2`).
* `round_root`: **for every fixed tree of unitary bases passing the operator balancing test and
  every root target with `‖A‖ ≤ c = 2^{-10}`, a fresh independent leaf draw on a grid
  `0 < g ≤ lamS l 0 / (64 √b)` gives an actual root block within `c/4` of the target with
  probability at least `1/2`.**
* `exists_grid`: for `0 < X ≤ 1`, a power-of-two step in the window `(X/2, X]` of Eq. (133).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Round

open Sec5 Depth

/-- The shape of the recursion for `d = 2^l`. -/
def shp (l : ℕ) : Shape where
  b := 2 ^ bexp l
  R := fun h => 2 ^ uu l (kk l - h)
  H := fun _ => 0
  hb := by positivity
  hR := fun _ => by positivity

/-- The colour bits `log s_j` at height `h + 1` (depth `j = k - h`). -/
def cbS (l h : ℕ) : ℕ := ff (uu l (kk l - h))

/-- `α_j` at height `h + 1`. -/
noncomputable def alS (l h : ℕ) : ℝ := Depth.al (uu l) (kk l - h)

/-- `λ` at height `h` (depth `k + 1 - h`). -/
noncomputable def lamS (l h : ℕ) : ℝ := Depth.lam (uu l) (kk l + 1 - h)

/-- `a` at height `h`. -/
noncomputable def aS (l h : ℕ) : ℝ := Depth.aa (uu l) (kk l + 1 - h)

/-- `t` at height `h`. -/
noncomputable def tS (l h : ℕ) : ℝ := Depth.tt (uu l) (kk l + 1 - h)

lemma shp_R_cast (l h : ℕ) : ((shp l).R h : ℝ) = Dd (uu l) (kk l - h) := by
  simp only [shp, Dd]; push_cast; ring

/-- The scale relations of Sections 5.1–5.3 hold for the schedule. -/
theorem scales {l : ℕ} (hl : 4095 ≤ l) :
    Scales (shp l) (cbS l) (alS l) (lamS l) (aS l) (tS l) (kk l + 1) where
  al_pos h _ := Depth.al_pos _ _
  lam_pos h _ := Depth.lam_pos _ _
  al_mul h hh := by
    have e1 : kk l + 1 - h = kk l - h + 1 := by omega
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [alS, lamS, shp_R_cast, e1, e2]
    exact Depth.al_mul _ _
  tt_succ h hh h0 := by
    have e1 : kk l + 1 - h = kk l - h + 1 := by omega
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [tS, shp_R_cast, e1, e2]
    exact tt_succ_le (ratios hl) (by omega)
  tt_le h hh := by
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [tS, e2]
    exact Depth.tt_le (ratios hl) (by omega)
  del_le h hh := by
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [tS, lamS, aS, cbS, e2]
    have hl0 := Depth.lam_pos (uu l) (kk l - h)
    unfold Depth.tt Depth.del Depth.rr
    rw [div_mul_cancel₀ _ hl0.ne']
    push_cast
    apply le_of_eq
    ring
  rr_aa h hh := by
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [aS, cbS, e2]
    have := Depth.rr_aa_le (ratios hl) (show kk l - h ≤ kk l by omega)
    unfold Depth.rr at this
    push_cast at this
    linarith
  lam_le h _ := Depth.lam_le_aa _ _

/-- For `h < kk l + 1` the scales satisfy `α √R a_h = 16 a_{h+1}`. -/
lemma aS_rel {l h : ℕ} (hh : h < kk l + 1) :
    alS l h * Real.sqrt ((shp l).R h) * aS l h = 16 * aS l (h + 1) := by
  have e1 : kk l + 1 - h = kk l - h + 1 := by omega
  have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
  simp only [alS, aS, shp_R_cast, e1, e2, Depth.aa]
  rw [Depth.al_mul_sqrt]
  have := Depth.sg_pos (uu l) (kk l - h)
  field_simp
  ring

lemma lamS_root (l : ℕ) : lamS l (kk l + 1) = 2⁻¹ ^ 10 := by
  simp [lamS, Depth.lam]

lemma aS_root (l : ℕ) : aS l (kk l + 1) = 2⁻¹ ^ 10 := by
  simp [aS, Depth.aa]

/-- The dimension at height `h` is `2^{zexp l (k + 1 - h)}`. -/
lemma dim_shp {l : ℕ} (hl : 4095 ≤ l) :
    ∀ h ≤ kk l + 1, (shp l).dim h = 2 ^ zexp l (kk l + 1 - h) := by
  intro h
  induction h with
  | zero =>
    intro _
    simp only [Shape.dim, Nat.sub_zero, zexp_leaf]
    rfl
  | succ h ih =>
    intro hh
    have e1 : kk l + 1 - h = kk l - h + 1 := by omega
    have e2 : kk l + 1 - (h + 1) = kk l - h := by omega
    simp only [Shape.dim]
    rw [ih (by omega), e1, e2, zexp_succ hl (show kk l - h ≤ kk l by omega), pow_add]
    rfl

/-! ### The operator balancing test and the envelopes -/

variable {sh : Shape} {cb : ℕ → ℕ}

/-- The operator part (92) of the balancing test at every internal node:
`‖(V A W†)_c‖ ≤ 16 ‖A‖ / √R` for all cells `c`. -/
def Bal (al : ℕ → ℝ) : (h : ℕ) → Bases sh cb h → Mat sh h → Prop
  | 0, _, _ => True
  | h + 1, B, A => (∀ c, ‖blkOf (B.1.V * A * (B.1.Wᴴ)) c‖ ≤ 16 / Real.sqrt (sh.R h) * ‖A‖) ∧
      ∀ c, Bal al h (B.2 c) (tgt al B.1 A c)

/-- Under the hypotheses of `fixed_of_bal`, assume positive `α` and `α √R a_h = 16 a_{h+1}`
below `K`. For a subtree of height at most `K`, `Uni`, `Bal` and the operator bound at its
root imply `Fixed`, including (100) at every internal node. -/
theorem fixed_of_bal {al aH : ℕ → ℝ} {K : ℕ} (hal : ∀ h < K, 0 < al h)
    (hrel : ∀ h < K, al h * Real.sqrt (sh.R h) * aH h = 16 * aH (h + 1)) :
    ∀ h ≤ K, ∀ (B : Bases sh cb h) (A : Mat sh h), Uni h B → Bal al h B A → ‖A‖ ≤ aH h →
      Fixed al aH h B A := by
  intro h
  induction h with
  | zero => intro _ _ _ _ _ _; trivial
  | succ h ih =>
    intro hK B A hU hB hA
    refine ⟨hU.1, hU.2.1, hA, fun c => ih (by omega) (B.2 c) _ (hU.2.2 c) (hB.2 c) ?_⟩
    have hα := hal h (by omega)
    have hR : 0 < Real.sqrt (sh.R h) := Real.sqrt_pos.2 (by exact_mod_cast sh.hR h)
    have hr := hrel h (by omega)
    have hb := hB.1 c
    unfold tgt
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
    have h1 : aH h = 16 * aH (h + 1) / (al h * Real.sqrt (sh.R h)) := by
      rw [← hr]; field_simp
    rw [h1, inv_mul_le_iff₀ hα]
    calc ‖blkOf (B.1.V * A * B.1.Wᴴ) c‖ ≤ 16 / Real.sqrt (sh.R h) * ‖A‖ := hb
      _ ≤ 16 / Real.sqrt (sh.R h) * aH (h + 1) := by gcongr
      _ = al h * (16 * aH (h + 1) / (al h * Real.sqrt (sh.R h))) := by field_simp

/-! ### The union bound for the schedule -/

/-- `fl h ≤ h z_h² e^{-m}` when every internal dimension is at least `m`. -/
lemma fl_le (m : ℝ) :
    ∀ h, (∀ h' < h, m ≤ sh.dim (h' + 1)) →
      fl sh h ≤ h * (sh.dim h : ℝ) ^ 2 * Real.exp (-m) := by
  intro h
  induction h with
  | zero => intro _; simp [fl]
  | succ h ih =>
    intro hm
    have h1 := ih fun h' hh' => hm h' (by omega)
    have h2 : Real.exp (-(sh.dim (h + 1) : ℝ)) ≤ Real.exp (-m) :=
      Real.exp_le_exp.2 (by linarith [hm h (by omega)])
    have hd : (sh.dim (h + 1) : ℝ) = sh.R h * sh.dim h := by
      simp only [Shape.dim]; push_cast; ring
    have hd1 : (1 : ℝ) ≤ sh.dim (h + 1) := by exact_mod_cast dim_pos sh (h + 1)
    have he := Real.exp_pos (-m)
    have hR : (0 : ℝ) ≤ (sh.R h : ℝ) ^ 2 := by positivity
    simp only [fl]
    calc Real.exp (-(sh.dim (h + 1) : ℝ)) + (sh.R h : ℝ) ^ 2 * fl sh h
        ≤ Real.exp (-m) + (sh.R h : ℝ) ^ 2 * (h * (sh.dim h : ℝ) ^ 2 * Real.exp (-m)) := by
          gcongr
      _ = Real.exp (-m) * (1 + h * (sh.dim (h + 1) : ℝ) ^ 2) := by rw [hd]; ring
      _ ≤ Real.exp (-m) * ((sh.dim (h + 1) : ℝ) ^ 2 + h * (sh.dim (h + 1) : ℝ) ^ 2) := by
          gcongr; nlinarith
      _ = ((h + 1 : ℕ) : ℝ) * (sh.dim (h + 1) : ℝ) ^ 2 * Real.exp (-m) := by push_cast; ring

lemma union_numeric {l : ℕ} (hl : 4095 ≤ l) :
    ((kk l + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l) ^ 2 * Real.exp (-((2 : ℝ) ^ (51 * l / 100))) ≤ 1 / 2 := by
  set e := 51 * l / 100
  set x : ℝ := (2 : ℝ) ^ e with hx
  have hx0 : 0 < x := by positivity
  have h8 : x ^ 8 / 40320 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx0.le 8
    norm_num [Nat.factorial] at this
    exact this
  have hexp : Real.exp (-x) ≤ 40320 / x ^ 8 := by
    rw [Real.exp_neg]
    have h0 : 0 < x ^ 8 / 40320 := by positivity
    calc (Real.exp x)⁻¹ ≤ (x ^ 8 / 40320)⁻¹ := inv_anti₀ h0 h8
      _ = 40320 / x ^ 8 := by rw [inv_div]
  have hk : ((kk l + 1 : ℕ) : ℝ) ≤ 2 ^ l := by
    have h1 := two_pow_kk_le l
    have h2 : kk l < 2 ^ kk l := Nat.lt_two_pow_self
    have h3 : l < 2 ^ l := Nat.lt_two_pow_self
    exact_mod_cast (show kk l + 1 ≤ 2 ^ l by omega)
  have hpow : 2 * 40320 * (2 : ℝ) ^ (3 * l) ≤ x ^ 8 := by
    have h1 : 3 * l + 17 ≤ 8 * e := by omega
    calc 2 * 40320 * (2 : ℝ) ^ (3 * l) ≤ 2 ^ 17 * 2 ^ (3 * l) := by gcongr; norm_num
      _ = 2 ^ (3 * l + 17) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (8 * e) := pow_le_pow_right₀ (by norm_num) h1
      _ = x ^ 8 := by rw [hx, ← pow_mul]; ring_nf
  have hx8 : 0 < x ^ 8 := by positivity
  calc ((kk l + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ l) ^ 2 * Real.exp (-x)
      ≤ 2 ^ l * ((2 : ℝ) ^ l) ^ 2 * (40320 / x ^ 8) := by gcongr
    _ = 40320 * (2 : ℝ) ^ (3 * l) / x ^ 8 := by
        rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hx8]; linarith

/-- **The union bound for `l ≥ 4095`**: `fl ≤ (k+1) d² e^{-d^{51/100}} ≤ 1/2`. -/
theorem fl_schedule {l : ℕ} (hl : 4095 ≤ l) : fl (shp l) (kk l + 1) ≤ 1 / 2 := by
  refine (fl_le ((2 : ℝ) ^ (51 * l / 100)) (kk l + 1) fun h' hh' => ?_).trans ?_
  · have e : kk l + 1 - (h' + 1) = kk l - h' := by omega
    rw [dim_shp hl (h' + 1) (by omega), e]
    have := zexp_lower hl (show kk l - h' ≤ kk l by omega)
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [dim_shp hl _ le_rfl, Nat.sub_self, zexp_zero]
    have := union_numeric hl
    push_cast at this ⊢
    exact this

/-! ### The rounding estimate on a fixed passing tree -/

/-- For `l ≥ 4095`, for every fixed tree of unitary
bases passing the operator balancing test, every root target with `‖A‖ ≤ c = 2^{-10}` and every
grid `0 < g ≤ lamS l 0 / (64 √b)`, a fresh independent leaf draw gives an actual root block within
`c/4` of the target with probability at least `1/2`. -/
theorem round_root {l : ℕ} (hl : 4095 ≤ l) {g : ℝ} (hg : 0 < g)
    (hgl : g ≤ lamS l 0 / (64 * Real.sqrt (shp l).b))
    (B : Bases (shp l) (cbS l) (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hU : Uni (kk l + 1) B) (hbal : Bal (alS l) (kk l + 1) B A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    1 / 2 ≤ (law g (alS l) (kk l + 1) B A).P
      {ω | ‖blk g (alS l) (kk l + 1) B A ω - A‖ ≤ 2⁻¹ ^ 10 / 4} := by
  have hS := scales hl
  have hF : Fixed (alS l) (aS l) (kk l + 1) B A :=
    fixed_of_bal (fun h _ => Depth.al_pos _ _) (fun h hh => aS_rel hh) (kk l + 1) le_rfl B A hU
      hbal (by rw [aS_root]; exact hA)
  have h1 := root_within hS hg hgl le_rfl B A hF
  have h2 := fl_schedule hl
  rw [lamS_root] at h1
  linarith

/-- For `0 < X ≤ 1`, a power-of-two step in the window `(X/2, X]` (Eq. (133)). -/
lemma exists_grid {X : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) : ∃ m : ℕ, X / 2 < 2⁻¹ ^ m ∧ 2⁻¹ ^ m ≤ X := by
  classical
  have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ m ≤ X := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hX (by norm_num : (2⁻¹ : ℝ) < 1)
    exact ⟨m, hm.le⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; linarith
  · have hlt := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at hlt
    have e : (2⁻¹ : ℝ) ^ Nat.find hex = 2⁻¹ ^ (Nat.find hex - 1) / 2 := by
      rw [div_eq_mul_inv, ← pow_succ]
      congr 1; omega
    rw [e]
    linarith

end Round

end Graded
