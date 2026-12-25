import GradedSynthesis.Tower.CheckCost
import GradedSynthesis.Exec.Cnt

/-!
# The settings and the random graphs of the coded levels, costed

* **Settings** (`Bank/BenesD.lean`): `decompOps k` counts one decomposition step on `2^(k+1)`
  positions (the matching on the `2^k` pairs, `Matching.solveOps`; the two inverse tables of
  `permOfInj`, each a scan per entry; the conjugation by `consE` and the colourings), `setOps k`
  the recursion of `setD`, `setOps_le`. `setDC k σ` is the counted settings table
  (`setDC_val`: its value is `setD k σ`). `listSetOps k h` adds the identity table and the `h`
  transpositions of `extPerm`. A full table is computed **once per routing subproblem**: both
  destination lists of every alternative of the accepted graph (`SpecW.setBits`).
* **Random graphs**: `SpecW.drawBits` charges the `3 R k` random bits of one drawn graph and
  their writing; `drawBitsCount` charges every draw up to the accepted one at every coded level,
  `E_drawBitsCount` (at most `70/61` draws per level in expectation).
* `towerSum f D`: the sum of a per-level cost over the coded levels; **`towerSum_le`**: if the
  per-level cost is at most `Ψ` of every bound on the level's tiles, shared ancillas and groups,
  the sum is at most `W · Ψ(W)` for the width cost `W` of the tower; `setBits_le_poly`,
  `drawBits_le_poly`.
-/

namespace Graded

namespace Bank

/-- **One decomposition step of `setD`** on `2^(k+1)` positions: the matching on the `2^k` pairs,
the two inverse tables, the conjugation and the colourings. -/
def decompOps (k : ℕ) : ℕ := Matching.solveOps (2 ^ k) + 16 * 4 ^ (k + 1)

/-- **The operations of `setD k`**: one decomposition and two half networks per level. -/
def setOps : ℕ → ℕ
  | 0 => 0
  | k + 1 => decompOps k + 2 * setOps k

lemma decompOps_le (k : ℕ) : decompOps k ≤ 94 * (2 ^ k + 1) ^ 4 := by
  unfold decompOps
  have h1 := Matching.solveOps_le (2 ^ k)
  have h2 : 16 * 4 ^ (k + 1) ≤ 64 * (2 ^ k + 1) ^ 4 := by
    have e : 4 ^ (k + 1) = 4 * (2 ^ k) ^ 2 := by
      rw [pow_succ, mul_comm, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      ring_nf
    rw [e]
    have : (2 ^ k) ^ 2 ≤ (2 ^ k + 1) ^ 4 := by
      calc (2 ^ k) ^ 2 ≤ (2 ^ k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
        _ ≤ (2 ^ k + 1) ^ 4 := Nat.pow_le_pow_right (by positivity) (by norm_num)
    calc 16 * (4 * (2 ^ k) ^ 2) = 64 * (2 ^ k) ^ 2 := by ring
      _ ≤ 64 * (2 ^ k + 1) ^ 4 := Nat.mul_le_mul_left 64 this
  omega

/-- **The settings are polynomial**: `setOps k ≤ 94 k 2^k (2^k + 1)^4`. -/
lemma setOps_le : ∀ k : ℕ, setOps k ≤ 94 * k * 2 ^ k * (2 ^ k + 1) ^ 4
  | 0 => by simp [setOps]
  | k + 1 => by
    have ih := setOps_le k
    have hd := decompOps_le k
    have hA : (2 ^ k + 1) ^ 4 ≤ (2 ^ (k + 1) + 1) ^ 4 :=
      Nat.pow_le_pow_left (by rw [pow_succ]; omega) 4
    have h1 : 1 + 2 * k * 2 ^ k ≤ (k + 1) * 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; nlinarith
    show decompOps k + 2 * setOps k ≤ 94 * (k + 1) * 2 ^ (k + 1) * (2 ^ (k + 1) + 1) ^ 4
    calc decompOps k + 2 * setOps k
        ≤ 94 * (2 ^ k + 1) ^ 4 + 2 * (94 * k * 2 ^ k * (2 ^ k + 1) ^ 4) := by omega
      _ = 94 * (1 + 2 * k * 2 ^ k) * (2 ^ k + 1) ^ 4 := by ring
      _ ≤ 94 * ((k + 1) * 2 ^ (k + 1)) * (2 ^ (k + 1) + 1) ^ 4 := by gcongr
      _ = 94 * (k + 1) * 2 ^ (k + 1) * (2 ^ (k + 1) + 1) ^ 4 := by ring

/-- **The counted settings table** of `net k` for `σ`: the value is `setD k σ`, the cost the
operation count of `setD` on words of `k + 2` bits. -/
def setDC (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)) : Exec.Cnt (SwI k → Bool) :=
  ⟨setD k σ, setOps k * (k + 2)⟩

@[simp] lemma setDC_val (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)) : (setDC k σ).val = setD k σ :=
  rfl

/-- The operations of the settings of one destination list: the identity table of the `2^k`
positions, the `h` transpositions of `extPerm`, and `setD`. -/
def listSetOps (k h : ℕ) : ℕ := 2 ^ k + 4 * h + setOps k

end Bank

namespace Tower

open Node Call Bank Prog

variable {K : ℕ} {hc jc : ℕ → ℕ}

/-- **The settings of an accepted graph at the level of `S`**: a full table for both lists of
every alternative (`Router.swSet` of `Router.lk`, `Router.perm`), on words of
`BatchW.wordBits` bits. -/
def SpecW.setBits {Tc wc : ℕ} (S : SpecW Tc wc) : ℕ :=
  2 * nGrp S.M S.q * listSetOps S.rt.k S.h * BatchW.wordBits S.rt.k S.h

/-- **The random bits of one drawn graph** at the level of `S` (three neighbours of `k` bits for
each of the `R` positions), and their writing. -/
def SpecW.drawBits {Tc wc : ℕ} (S : SpecW Tc wc) : ℕ := 2 * (3 * S.R * S.rt.k)

/-- The sum of a per-level cost over the coded levels of a tower description. -/
def towerSum (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ) : {H T w : ℕ} → TD K hc jc H T w → ℕ
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node D S _ => towerSum f D + f S

/-- **A per-draw cost of every draw up to the accepted one**, at every coded level. -/
noncomputable def drawSum (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ) (n : ℕ) :
    {H T w : ℕ} → (D : TD K hc jc H T w) → Draws n D → ℝ
  | _, _, _, .leaf _ _ _, _ => 0
  | _, _, _, .node D S _, d =>
    drawSum f n D d.1 + retryCost (fun _ => (f S : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n d.2

/-- **The expected per-draw cost** is at most `70/61` times its value at every coded level. -/
theorem E_drawSum (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ) (n : ℕ) :
    ∀ {H T w : ℕ} (D : TD K hc jc H T w),
      (drawLaw n D).E (drawSum f n D) ≤ 70 / 61 * towerSum f D
  | _, _, _, .leaf _ _ _ => by
    simp [drawSum, towerSum, FinLaw.E]
  | _, _, _, .node D S hM => by
    have h1 := E_drawSum f n D
    have h2 := BatchW.E_checkCost_le S.m S.hm S.hdraw S.rt.hh n (Nat.cast_nonneg (α := ℝ) (f S))
    have e : (drawLaw n (TD.node D S hM)).E (drawSum f n (TD.node D S hM)) =
        (drawLaw n D).E (drawSum f n D) +
          (attLaw (graphLaw S.R S.rt.k) n).E
            (retryCost (fun _ => (f S : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n) := by
      show ((drawLaw n D).prod (attLaw (graphLaw S.R S.rt.k) n)).E
          (fun d => drawSum f n D d.1 +
            retryCost (fun _ => (f S : ℝ)) (BatchW.GraphOK S.m S.rt.hh) n d.2) = _
      rw [FinLaw.E_add', FinLaw.E_prod_fst, FinLaw.E_prod_snd]
    rw [e]
    simp only [towerSum]
    push_cast
    linarith

/-- The random-bit cost of all draws (up to the accepted one at every level). -/
noncomputable abbrev drawBitsCount (n : ℕ) {H T w : ℕ} (D : TD K hc jc H T w) : Draws n D → ℝ :=
  drawSum (fun S => S.drawBits) n D

/-- **The expected random-bit cost of the graphs.** -/
theorem E_drawBitsCount (n : ℕ) {H T w : ℕ} (D : TD K hc jc H T w) :
    (drawLaw n D).E (drawBitsCount n D) ≤ 70 / 61 * towerSum (fun S => S.drawBits) D :=
  E_drawSum _ n D

/-! ### Polynomial in the width of the tower -/

/-- The polynomial of the per-level costs. -/
noncomputable def levelPoly (W : ℝ) : ℝ := 200 * W ^ 2 * (W + 1) ^ 4 * (2 * W + 2)

lemma levelPoly_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ levelPoly W := by
  unfold levelPoly; positivity

lemma levelPoly_mono {W W' : ℝ} (h0 : 0 ≤ W) (h : W ≤ W') : levelPoly W ≤ levelPoly W' := by
  unfold levelPoly
  have hW' : 0 ≤ W' := le_trans h0 h
  have h1 : W ^ 2 ≤ W' ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (W + 1) ^ 4 ≤ (W' + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h3 : 2 * W + 2 ≤ 2 * W' + 2 := by linarith
  have h4 : 200 * W ^ 2 * (W + 1) ^ 4 ≤ 200 * W' ^ 2 * (W' + 1) ^ 4 :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  exact mul_le_mul h4 h3 (by linarith) (by positivity)

/-- The level parameters are bounded by any bound on tiles, shared ancillas and groups. -/
lemma level_params_le {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ}
    (hW : (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W) :
    (S.h : ℝ) ≤ W ∧ (nGrp S.M S.q : ℝ) ≤ W ∧ (S.R : ℝ) ≤ W ∧ (S.rt.k : ℝ) ≤ W ∧
      ((2 ^ S.rt.k : ℕ) : ℝ) ≤ W ∧ ((S.rt.k * 2 ^ S.rt.k : ℕ) : ℝ) ≤ W := by
  have ha : (BatchW.ancN S.rt.k S.R : ℝ) =
      2 ^ S.rt.k + 2 * (S.rt.k * 2 ^ S.rt.k + 3 * S.R) := by
    unfold BatchW.ancN; push_cast; ring
  have hk : (S.rt.k : ℝ) ≤ 2 ^ S.rt.k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h0 : (0 : ℝ) ≤ S.h := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ nGrp S.M S.q := Nat.cast_nonneg _
  have hR : (0 : ℝ) ≤ S.R := Nat.cast_nonneg _
  have hkk : (0 : ℝ) ≤ S.rt.k * 2 ^ S.rt.k := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by push_cast; linarith,
    by push_cast; linarith⟩

/-- **The settings of one level are polynomial** in any bound on its parameters. -/
lemma setBits_le_poly {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ}
    (hW : (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W) :
    (S.setBits : ℝ) ≤ levelPoly W := by
  obtain ⟨hh, hg, -, hk, h2k, hk2k⟩ := level_params_le S hW
  have hW0 : 0 ≤ W := le_trans (Nat.cast_nonneg _) hh
  have hset := setOps_le S.rt.k
  have hs : (setOps S.rt.k : ℝ) ≤ 94 * W * (W + 1) ^ 4 := by
    have e : (setOps S.rt.k : ℝ) ≤ 94 * ((S.rt.k * 2 ^ S.rt.k : ℕ) : ℝ) *
        ((2 ^ S.rt.k : ℕ) + 1 : ℝ) ^ 4 := by
      have := hset
      have : (setOps S.rt.k : ℝ) ≤ ((94 * S.rt.k * 2 ^ S.rt.k * (2 ^ S.rt.k + 1) ^ 4 : ℕ) : ℝ) :=
        by exact_mod_cast this
      refine this.trans (le_of_eq ?_)
      push_cast; ring
    refine e.trans ?_
    have : ((2 ^ S.rt.k : ℕ) + 1 : ℝ) ^ 4 ≤ (W + 1) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    exact mul_le_mul (by linarith) this (by positivity) (by positivity)
  have hl : (listSetOps S.rt.k S.h : ℝ) ≤ 99 * W * (W + 1) ^ 4 := by
    unfold listSetOps
    push_cast
    have : W ≤ W * (W + 1) ^ 4 := le_mul_of_one_le_right hW0 (one_le_pow₀ (by linarith))
    have h2k' : ((2 : ℝ) ^ S.rt.k) ≤ W := by exact_mod_cast h2k
    linarith
  have hwb : (BatchW.wordBits S.rt.k S.h : ℝ) ≤ 2 * W + 2 := by
    unfold BatchW.wordBits
    have := BatchW.clog_le_self S.h
    have : (Nat.clog 2 S.h : ℝ) ≤ S.h := by exact_mod_cast this
    push_cast; linarith
  unfold SpecW.setBits levelPoly
  push_cast
  have e1 : 2 * (nGrp S.M S.q : ℝ) * listSetOps S.rt.k S.h ≤ 2 * W * (99 * W * (W + 1) ^ 4) :=
    mul_le_mul (by linarith) hl (by positivity) (by positivity)
  have e2 : 2 * (nGrp S.M S.q : ℝ) * listSetOps S.rt.k S.h * BatchW.wordBits S.rt.k S.h ≤
      2 * W * (99 * W * (W + 1) ^ 4) * (2 * W + 2) :=
    mul_le_mul e1 hwb (by positivity) (by positivity)
  have e3 : 2 * W * (99 * W * (W + 1) ^ 4) * (2 * W + 2) ≤ 200 * W ^ 2 * (W + 1) ^ 4 * (2 * W + 2) := by
    have : 0 ≤ W ^ 2 * (W + 1) ^ 4 * (2 * W + 2) := by positivity
    nlinarith
  linarith

/-- **The random bits of one draw are polynomial** in any bound on the level's parameters. -/
lemma drawBits_le_poly {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ}
    (hW : (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W) :
    (S.drawBits : ℝ) ≤ levelPoly W := by
  obtain ⟨hh, -, hR, hk, -, -⟩ := level_params_le S hW
  have hW0 : 0 ≤ W := le_trans (Nat.cast_nonneg _) hh
  unfold SpecW.drawBits levelPoly
  push_cast
  have h1 : 2 * (3 * (S.R : ℝ) * S.rt.k) ≤ 6 * W ^ 2 := by
    have := mul_le_mul hR hk (Nat.cast_nonneg _) hW0
    nlinarith
  have h2 : 1 ≤ (W + 1) ^ 4 * (2 * W + 2) := by
    have : 1 ≤ (W + 1) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  have h3 : 0 ≤ W ^ 2 := by positivity
  nlinarith

variable (bexp m nb : ℕ)

/-- **A per-level cost bounded by `Ψ` of the level's parameters sums to at most `W · Ψ(W)`**
over the coded levels, for the width cost `W` of the tower at any label sizes. -/
theorem towerSum_le (f : ∀ {Tc wc : ℕ}, SpecW Tc wc → ℕ)
    (hf : ∀ {Tc wc : ℕ} (S : SpecW Tc wc) {W : ℝ},
      (S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q : ℝ) ≤ W → (f S : ℝ) ≤ levelPoly W) :
    ∀ {H T w : ℕ} (D : TD K hc jc H T w) (lz lw : ℕ),
      (towerSum f D : ℝ) ≤ (tower bexp m nb D).wcost lz lw *
        levelPoly ((tower bexp m nb D).wcost lz lw)
  | _, _, _, .leaf ah al eAd, lz, lw => by
    have h0 := leaf_wcost_nonneg (K := K) bexp m nb ah al eAd lz lw
    simp only [towerSum, Nat.cast_zero]
    exact mul_nonneg h0 (levelPoly_nonneg h0)
  | _, _, _, .node (H := H) D S hM, lz, lw => by
    set W' := (tower bexp m nb D).wcost lz (lw + 2 + Fintype.card (PSG (hc H) (jc H))) with hW'
    set W := (tower bexp m nb (TD.node D S hM)).wcost lz lw with hW
    have h0 : 0 ≤ W' := tower_wcost_nonneg bexp m nb D _ _
    have hge := wcost_node_ge bexp m nb D S hM lz lw h0
    have ih := towerSum_le f hf D lz (lw + 2 + Fintype.card (PSG (hc H) (jc H)))
    rw [← hW'] at ih
    have hS : (f S : ℝ) ≤ levelPoly W := hf S (by linarith)
    have hWW : W' ≤ W - 1 := by
      have : (0 : ℝ) ≤ S.h + BatchW.ancN S.rt.k S.R + nGrp S.M S.q := by positivity
      linarith
    have hm : levelPoly W' ≤ levelPoly W := levelPoly_mono h0 (by linarith)
    have hp0 : 0 ≤ levelPoly W' := levelPoly_nonneg h0
    have h1 : W' * levelPoly W' ≤ (W - 1) * levelPoly W :=
      mul_le_mul hWW hm hp0 (by linarith)
    simp only [towerSum]
    push_cast
    nlinarith

end Tower

end Graded
