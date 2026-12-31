import GradedSynthesis.Sec4.Concrete
import GradedSynthesis.Sec5.Prop51
import GradedSynthesis.Sec2.Node
import GradedSynthesis.Sec3.Balance
import GradedSynthesis.Analysis.TracePower

/-!
# The node data on the public shape

From a schedule `S` and a root amplitude `c` this file builds, from the graded map, the balancing
lemma and the schedule, the objects that the fixed-error analysis takes as parameters.

* `S.shape` (`Sec5.Shape`): leaf dimension `b = 2^{bexp}`, splitting ratio
  `R k = D_{L−1−k} = 2^{e_{L−1−k}}` at height `k + 1`.
* `S.grp k`: a balanced assignment of the `D` block indices of a node to the `s = 2^{f}`
  colours. Each colour receives exactly `D/s` indices (`grp_card`).
* `S.SigmaF`: the free public choices of the construction, one per height: an identification
  `σ k` of the word qubits with the data index, and a threshold `thr k` of the clipping rule.
* `S.WC`: a **word choice**, a pair of words of public length `≤ nbW n` for every candidate at
  every height; `S.vwW σf θ k A'` are its actual matrices `reindex σ σ (listOp w)` (`σ = σf.σ k`
  identifies the qubits with the data index; the balancing lemma holds for every identification,
  and the circuit uses the one induced by its wire layout). `S.wc0 σf` is the canonical choice:
  words of the balancing lemma chosen by existence (the empty words when none exist, for small
  `n`).
* `S.dataW σf θ c` (`Sec5.Data`), and `S.data σf c = S.dataW σf (S.wc0 σf) c`: `ς_{k+1} = s/(2D)`,
  `δ_{k+1} = K₁ r² a³`, the grid `g = 2^{−m}`, the graded map `𝓕` of Section 4.2 with
  the colouring `grp`, the basis words, and the **trace-power
  clipping rule** `tpClip` (`Analysis/TracePower.lean`): the remainder `R` of a trial is kept if
  `Tr (Rᴴ R)^p ≤ τ` and replaced by `0` otherwise, with `p = 2^{pexp}`, `pexp = ⌈log₂ n⌉`, and the
  threshold `τ = σf.thr k` clamped into the window `[z (δ/2)^{2p}, δ^{2p}]`. Everything proved
  for `S.data σf c` therefore holds for every choice of thresholds; a compiler takes dyadic
  thresholds inside the windows, for which the rule is an exact comparison in `ℤ[√2, 1/2]`.
* `S.par c` (`Sec5.Par`): `a_H`, `λ_H` (the amplitude and scale steps, by height), `β`, the
  prefix boundary `hE = L − J`, and the admissibility `‖A‖ ≤ a`, `τ(A) ≤ μλ` (the envelopes).

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Graded.Sec4

open Graded.Sec5

namespace Sched

variable (S : Sched)

/-! ### The shape -/

/-- The public shape: `b = 2^{bexp}`, `R k = 2^{e_{L−1−k}}` for `k < L`; a node of height
`k + 1` (depth `L − 1 − k`) is allowed `3n²` pilots at the late depths `j > J` and none at the
prefix depths. -/
def shape : Shape where
  b := 2 ^ S.bexp
  R k := if k < S.L then 2 ^ S.e (S.L - 1 - k) else 1
  H k := if k + 1 < S.L - S.J then 3 * S.n ^ 2 else 0
  hb := by positivity
  hR k := by split_ifs <;> positivity

lemma R_eq {k : ℕ} (hk : k < S.L) : S.shape.R k = 2 ^ S.e (S.L - 1 - k) := by
  simp [shape, hk]

lemma H_late {k : ℕ} (hk : k + 1 < S.L - S.J) : S.shape.H k = 3 * S.n ^ 2 := by
  simp [shape, hk]

lemma H_prefix {k : ℕ} (hk : S.L - S.J ≤ k + 1) : S.shape.H k = 0 := by
  simp [shape, Nat.not_lt.2 hk]

/-- The exponent of the dimension at height `H`. -/
def hexp (H : ℕ) : ℕ := S.bexp + ∑ i ∈ range H, S.e (S.L - 1 - i)

lemma dim_eq : ∀ H, H ≤ S.L → S.shape.dim H = 2 ^ S.hexp H
  | 0, _ => by simp [Shape.dim, shape, hexp]
  | H + 1, hH => by
    show S.shape.R H * S.shape.dim H = _
    rw [dim_eq H (by omega), S.R_eq (by omega), hexp, hexp, sum_range_succ, ← pow_add]
    congr 1; ring

/-- `hexp H + ∑_{j < L−H} e_j = n − 1`. -/
lemma hexp_add (hS : S.OK) {H : ℕ} (hH : H ≤ S.L) :
    S.hexp H + ∑ j ∈ range (S.L - H), S.e j = S.n - 1 := by
  have h1 : ∑ i ∈ range H, S.e (S.L - 1 - i) = ∑ i ∈ range H, S.e (S.L - H + i) := by
    rw [← sum_range_reflect (fun i => S.e (S.L - H + i)) H]
    exact sum_congr rfl fun i hi => by rw [mem_range] at hi; congr 1; omega
  have h2 := sum_range_add S.e (S.L - H) H
  rw [show S.L - H + H = S.L by omega] at h2
  have := hS.sum_e
  unfold hexp
  omega

lemma hexp_L (hS : S.OK) : S.hexp S.L = S.n - 1 := by
  have := S.hexp_add hS le_rfl
  simpa using this

lemma bexp_le_hexp (H : ℕ) : S.bexp ≤ S.hexp H := by unfold hexp; omega

/-- Internal dimensions are at least `2^{⌈5(n−1)/8⌉}`. -/
lemma zexp_le_hexp (hS : S.OK) {H : ℕ} (h1 : 1 ≤ H) (hH : H ≤ S.L) : zexp S.n ≤ S.hexp H := by
  have h := S.hexp_add hS hH
  have h2 : ∑ j ∈ range (S.L - H), S.e j ≤ ∑ j ∈ range (S.L - 1), S.e j :=
    sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h3 := hS.int_le
  have h4 := zexp_add_Tint S.n (by have := hS.n_ge; omega)
  omega

lemma e_le_n (hS : S.OK) {j : ℕ} (hj : j < S.L) : S.e j ≤ S.n - 1 := by
  have h := single_le_sum (f := S.e) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  have := hS.sum_e
  omega

lemma hexp_le (hS : S.OK) {H : ℕ} (hH : H ≤ S.L) : S.hexp H ≤ S.n - 1 := by
  have := S.hexp_add hS hH; omega

lemma bexp_ge (hS : S.OK) : 5 ≤ S.bexp := by
  have h1 := hS.b_lo
  have h2 : 2 ^ 5 ≤ S.n ^ 5 := Nat.pow_le_pow_left hS.n_ge 5
  by_contra h
  have : 2 ^ S.bexp < 2 ^ 5 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-! ### Colour groups -/

/-- The colour exponent at height `k + 1`. -/
def hc (k : ℕ) : ℕ := if k < S.L then S.f (S.L - 1 - k) else 0

/-- The number `D/s` of block indices per colour. -/
def mc (k : ℕ) : ℕ := S.shape.R k / 2 ^ S.hc k

/-- A balanced colouring of the block indices. -/
noncomputable def grp (k : ℕ) (i : Fin (S.shape.R k)) : Sec2.Col (S.hc k) := by
  classical
  exact if h : Fintype.card (Fin (S.shape.R k)) =
      Fintype.card (Sec2.Col (S.hc k) × Fin (S.mc k)) then
    (Fintype.equivOfCardEq h i).1 else fun _ => false

lemma mc_eq (hS : S.OK) {k : ℕ} (hk : k < S.L) :
    S.mc k = 2 ^ (S.e (S.L - 1 - k) - S.f (S.L - 1 - k)) := by
  have hfe := S.f_le_e hS (S.L - 1 - k) (by omega)
  rw [mc, S.R_eq hk, hc, if_pos hk, Nat.pow_div hfe (by norm_num)]

lemma card_grp (hS : S.OK) {k : ℕ} (hk : k < S.L) :
    Fintype.card (Fin (S.shape.R k)) = Fintype.card (Sec2.Col (S.hc k) × Fin (S.mc k)) := by
  have hfe := S.f_le_e hS (S.L - 1 - k) (by omega)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, S.mc_eq hS hk, S.R_eq hk,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hc, if_pos hk, ← pow_add]
  congr 1; omega

lemma grp_card (hS : S.OK) {k : ℕ} (hk : k < S.L) (t : Sec2.Col (S.hc k)) :
    (univ.filter fun i => S.grp k i = t).card = S.mc k := by
  classical
  have h := S.card_grp hS hk
  set eqv := Fintype.equivOfCardEq h with heqv
  have hg : ∀ i, S.grp k i = (eqv i).1 := by
    intro i; unfold grp; rw [dif_pos h]
  calc (univ.filter fun i => S.grp k i = t).card
      = (univ.filter fun p : Sec2.Col (S.hc k) × Fin (S.mc k) => p.1 = t).card := by
        apply card_equiv eqv
        intro i
        simp [hg]
    _ = (({t} : Finset (Sec2.Col (S.hc k))) ×ˢ (univ : Finset (Fin (S.mc k)))).card := by
        congr 1; ext p
        simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    _ = S.mc k := by rw [card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

/-! ### The basis words of the balancing lemma -/

/-- The number of qubits of the data index at height `k + 1`, minus two. -/
def qk (k : ℕ) : ℕ := S.hexp (k + 1) - 2

/-- Words satisfying the balancing bounds for the candidate `A` (`Sec3.Flat`). -/
abbrev GoodW {q D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ)
    (σ : Bits (Fin (q + 2)) ≃ Fin D × Y) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ)
    (wV wW : List (Gate (Fin (q + 2)))) : Prop :=
  Sec3.Flat n σ A wV wW

/-- The word-length constant of the balancing lemma (`Sec3.CwW`; the design walk has length at most
`C_w (n+1)^{C_w}`). -/
noncomputable def Cw0 : ℕ := Sec3.CwW

/-- **The public length bound of the basis words**: `Cw₀ (n + 1)^{Cw₀}`. -/
noncomputable def nbW (n : ℕ) : ℕ := Cw0 * (n + 1) ^ Cw0

/-- The free public choices of the construction, one per height:

* `σ k`: an identification of the word qubits with the data index (used where the cardinalities
  agree). The balancing lemma holds for every such identification; the circuit uses the one
  induced by its wire layout.
* `thr k`: the threshold of the trace-power clipping rule at height `k + 1`. Every real value is
  allowed (it is clamped into the window in which the rule is valid, `tpThr`). -/
structure SigmaF where
  σ : ∀ k, Fintype.card (Bits (Fin (S.qk k + 2))) =
    Fintype.card (Fin (S.shape.R k) × Ix S.shape k) →
    (Bits (Fin (S.qk k + 2)) ≃ Fin (S.shape.R k) × Ix S.shape k)
  thr : ℕ → ℝ

/-- The default choices. -/
noncomputable def σ0 : S.SigmaF := ⟨fun _ h => Fintype.equivOfCardEq h, fun _ => 0⟩

/-- Good words of public length for the candidate `A`. -/
def GoodWL {q D : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ)
    (σ : Bits (Fin (q + 2)) ≃ Fin D × Y) (A : Matrix (Fin D × Y) (Fin D × Y) ℂ) : Prop :=
  ∃ wV wW : List (Gate (Fin (q + 2))), wV.length ≤ nbW n ∧ wW.length ≤ nbW n ∧
    GoodW n σ A wV wW

/-- Words of the public length `nbW n` on the `qk k + 2` word qubits of height `k + 1`. -/
abbrev BW (k : ℕ) : Type := {w : List (Gate (Fin (S.qk k + 2))) // w.length ≤ nbW S.n}

/-- The empty word. -/
def bw0 (k : ℕ) : S.BW k := ⟨[], by simp⟩

/-- **A choice of basis words**: a pair `(V`-word, `W`-word`)` of public length for every candidate
at every height. The fixed-error analysis takes the words as a fixed function of the candidate;
the construction is proved for every choice whose child targets are admissible on the candidate
envelope (`WordsOK`, `Sec4/Discharge.lean`). The canonical choice is `wc0`; the compiler's choice
is a table of accepted proposals (`Sec4/Words.lean`). -/
abbrev WC : Type := ∀ k, Mat S.shape (k + 1) → S.BW k × S.BW k

/-- **The canonical word choice**: words satisfying the balancing bounds through the
identifications of `σf`, chosen by existence (the empty words when there are none). -/
noncomputable def wc0 (σf : S.SigmaF) : S.WC := fun k A' => by
  classical
  exact if h : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k) then
    if hw : GoodWL S.n (σf.σ k h) A' then
      (⟨hw.choose, hw.choose_spec.choose_spec.1⟩,
        ⟨hw.choose_spec.choose, hw.choose_spec.choose_spec.2.1⟩)
    else (S.bw0 k, S.bw0 k)
  else (S.bw0 k, S.bw0 k)

/-- The actual matrices of a pair of words at height `k + 1`, through the identifications `σf`. -/
noncomputable def vwP (σf : S.SigmaF) (k : ℕ) (p : S.BW k × S.BW k) :
    Mat S.shape (k + 1) × Mat S.shape (k + 1) := by
  classical
  exact if h : Fintype.card (Bits (Fin (S.qk k + 2))) =
      Fintype.card (Fin (S.shape.R k) × Ix S.shape k) then
    (Matrix.reindex (σf.σ k h) (σf.σ k h) (Circ.listOp p.1.1),
      Matrix.reindex (σf.σ k h) (σf.σ k h) (Circ.listOp p.2.1))
  else (1, 1)

lemma vwP_unitary (σf : S.SigmaF) (k : ℕ) (p : S.BW k × S.BW k) :
    (S.vwP σf k p).1 ∈ Matrix.unitaryGroup (Ix S.shape (k + 1)) ℂ ∧
      (S.vwP σf k p).2 ∈ Matrix.unitaryGroup (Ix S.shape (k + 1)) ℂ := by
  classical
  unfold vwP
  split_ifs with h
  · exact ⟨Tr.reindex_mem_unitaryGroup _ (Sec3.listOp_mem' _),
      Tr.reindex_mem_unitaryGroup _ (Sec3.listOp_mem' _)⟩
  · exact ⟨one_mem _, one_mem _⟩

/-- The basis words (as actual matrices) of the word choice `θ` for the candidate `A'` at height
`k + 1`. -/
noncomputable def vwW (σf : S.SigmaF) (θ : S.WC) (k : ℕ) (A' : Mat S.shape (k + 1)) :
    Mat S.shape (k + 1) × Mat S.shape (k + 1) :=
  S.vwP σf k (θ k A')

lemma vwW_unitary (σf : S.SigmaF) (θ : S.WC) (k : ℕ) (A' : Mat S.shape (k + 1)) :
    (S.vwW σf θ k A').1 ∈ Matrix.unitaryGroup (Ix S.shape (k + 1)) ℂ ∧
      (S.vwW σf θ k A').2 ∈ Matrix.unitaryGroup (Ix S.shape (k + 1)) ℂ :=
  S.vwP_unitary σf k _

/-! ### The grid -/

/-- The grid exponent `m`: the least `m` with `2^{−m} ≤ βλ_L/√b`. -/
noncomputable def gexp (c : ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) then
    Nat.find h else 0

/-- The common leaf grid `g = 2^{−m}`. -/
noncomputable def grid (c : ℝ) : ℝ := (1 / 2 : ℝ) ^ S.gexp c

lemma grid_pos (c : ℝ) : 0 < S.grid c := by unfold grid; positivity

lemma grid_le {c : ℝ} (hc : 0 < c) :
    S.grid c ≤ β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) := by
  classical
  have hpos : 0 < β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) := by
    have := lam_pos (S := S) hc S.L
    have := β_pos
    have : 0 < Real.sqrt ((2 : ℝ) ^ S.bexp) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ β * S.lam c S.L / Real.sqrt (2 ^ S.bexp) := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, hm.le⟩
  unfold grid gexp
  rw [dif_pos h]
  exact Nat.find_spec h

/-! ### The data and parameters of the fixed-error analysis -/

/-- The exponent of the trace-power clipping rule: `p = 2^{pexp}` is the least power of two with
`p ≥ n`, so that every block dimension satisfies `z ≤ 2^{n-1} ≤ 2^{2p}`. -/
def pexp : ℕ := Nat.clog 2 S.n

lemma n_le_two_pow_pexp : S.n ≤ 2 ^ S.pexp := Nat.le_pow_clog (by norm_num) _

/-- The weights `ς` by height. -/
noncomputable def ςh (k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ S.L then S.ςd (S.L - k) else 1

/-- The radii `δ` by height. -/
noncomputable def δh (c : ℝ) (k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ S.L then S.del c (S.L - k) else 1

/-- The node data for the word choice `θ` (basis words through the identifications of `σf`,
trace-power clipping with the thresholds of `σf`). -/
noncomputable def dataW (σf : S.SigmaF) (θ : S.WC) (c : ℝ) : Data S.shape where
  ς := S.ςh
  δ := S.δh c
  g := S.grid c
  F k := Sec2.Fmap (Sec2.nodeCol (S.grp k))
  V k A := (S.vwW σf θ k A).1
  W k A := (S.vwW σf θ k A).2
  clp k := tpClip S.pexp (S.δh c (k + 1)) (σf.thr k)

/-- **The node data with the canonical words** of the balancing lemma. -/
noncomputable abbrev data (σf : S.SigmaF) (c : ℝ) : Data S.shape := S.dataW σf (S.wc0 σf) c

/-- The child targets of a pair of words `p` at the candidate `A'` of height `k + 1`. For the word
choice `θ` these are the child targets of the fixed-error analysis (`tgtC_dataW`). -/
noncomputable def ctgtP (σf : S.SigmaF) (k : ℕ) (A' : Mat S.shape (k + 1)) (p : S.BW k × S.BW k)
    (cc : Cell S.shape k) : Mat S.shape k :=
  (((S.ςh (k + 1))⁻¹ : ℝ) : ℂ) • blkOf ((S.vwP σf k p).1 * A' * ((S.vwP σf k p).2)ᴴ) cc

lemma tgtC_dataW (σf : S.SigmaF) (θ : S.WC) (c : ℝ) (k : ℕ) (A' : Mat S.shape (k + 1))
    (cc : Cell S.shape k) : tgtC (S.dataW σf θ c) k A' cc = S.ctgtP σf k A' (θ k A') cc := rfl

/-- The public parameters. -/
noncomputable def par (c : ℝ) : Par S.shape where
  L := S.L
  n := S.n
  a H := S.amp c (S.L - H)
  lam H := S.lam c (S.L - H)
  β := β
  hE := S.L - S.J
  c := c
  Adm k A := ‖A‖ ≤ S.amp c (S.L - k) ∧
    fnorm A / Real.sqrt (S.shape.dim k) ≤ S.μ c (S.L - k) * S.lam c (S.L - k)

lemma ςh_succ {k : ℕ} (hk : k < S.L) : S.ςh (k + 1) = S.ςd (S.L - 1 - k) := by
  unfold ςh; rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega

lemma data_ς {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (hk : k < S.L) :
    (S.dataW σf θ c).ς (k + 1) = S.ςd (S.L - 1 - k) := S.ςh_succ hk

lemma data_δ {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ S.L) :
    (S.dataW σf θ c).δ k = S.del c (S.L - k) := by
  show S.δh c k = _
  unfold δh; rw [if_pos ⟨h1, hk⟩]

lemma data_ς' {σf : S.SigmaF} {θ : S.WC} {c : ℝ} {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ S.L) :
    (S.dataW σf θ c).ς k = S.ςd (S.L - k) := by
  show S.ςh k = _
  unfold ςh; rw [if_pos ⟨h1, hk⟩]

lemma δh_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < S.δh c k := by
  unfold δh; split_ifs
  · exact del_pos hc _
  · exact one_pos

lemma data_δ_pos {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < (S.dataW σf θ c).δ k := S.δh_pos hc k

lemma ςh_pos (k : ℕ) : 0 < S.ςh k := by
  unfold ςh; split_ifs
  · exact S.ςd_pos _
  · exact one_pos

/-- The clipping rule of the data is the trace-power rule at the radius `δ` of the node. -/
lemma data_clp {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (k : ℕ) :
    (S.dataW σf θ c).clp k = tpClip S.pexp ((S.dataW σf θ c).δ (k + 1)) (σf.thr k) := rfl

/-- **The clipped remainder has norm at most `δ`**, at every height and for every threshold. -/
lemma norm_data_clp_le {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (R : Mat S.shape (k + 1)) :
    ‖(S.dataW σf θ c).clp k R‖ ≤ (S.dataW σf θ c).δ (k + 1) := by
  rw [data_clp]
  exact norm_tpClip_le _ (S.data_δ_pos hc _).le _ R

/-- **A remainder of norm at most `δ/2` is not clipped**, for every threshold. -/
lemma data_clp_eq (hS : S.OK) {σf : S.SigmaF} {θ : S.WC} {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : k < S.L) {R : Mat S.shape (k + 1)} (hR : ‖R‖ ≤ (S.dataW σf θ c).δ (k + 1) / 2) :
    (S.dataW σf θ c).clp k R = R := by
  rw [data_clp]
  refine tpClip_eq _ (S.data_δ_pos hc _).le _ ?_ hR
  rw [card_Ix, S.dim_eq _ (by omega)]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := S.hexp_le hS (H := k + 1) (by omega)
  have h2 := S.n_le_two_pow_pexp
  omega

end Sched

end Graded.Sec4
