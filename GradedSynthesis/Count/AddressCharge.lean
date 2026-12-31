import GradedSynthesis.Count.Tower

/-!
# The address lemma: the address count and the address work, for every tower

The address lemma of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md),
for every tower `D : TD K hc jc H T w`, with arbitrary colour
bits `h_i = hc i` and intra bits `j_i = jc i` per level (`s_i = 2^{h_i}` colours,
`D_i = 2^{h_i + j_i}` fine blocks), without the schedule hypotheses of `LInv`. Indices are
heights: the large leaf is at height `1` (depth `H − 1` from the top), and the node level at
height `i + 1` has shape `(hc i, jc i)`; the leaf's own shape is not counted, as in the lemma.

* **Address count** (`C = 16`). A node level with shape `(h, j)`,
  called with `lw` decoded label wires, evaluates its child's cost at `lw + 2(h + j) + 4` wires
  (`tower_node_tcost_child`, `tower_node_wcost_child`; `childLabel_eq`). Following these
  labels down, the level at depth `k < H` receives `lw + addrBits hc jc (Ico (H − k) H)` wires
  (`depthLabel`, `depthLabel_eq`), and `2^{depthLabel} = 2^{lw} · 16^k ∏ D_i^2` over the `k`
  levels above it (`two_pow_depthLabel`, from `two_pow_addrBits`): `I_k = 16^k (d/z_k)^2`.
* **Address work** (`C = 64/3`). The indicator coefficients `b` (of
  `2^lw`) of the affine bounds on the non-Clifford cost and width of a tower of height `H` satisfy
  `b + 3 ≤ 41 · 2^{addrExp hc jc H} = 41 ∏_{1 ≤ i < H} 64 s_i D_i^2` (`towerAffT_b_le`,
  `towerAffW_b_le`, `two_pow_addrExp`; `addrExp_eq_addrBits` splits the exponent into the
  address count and `h_i + 2` per level). With `E_j = 3^j ∏ s_i` invocations at the depth
  `j = H − 1` of the large leaf this is `41 (64/3)^j E_j (d/z_j)^2`, one term of the sum in the
  address work. The coefficient `b` accumulates the indicators of the decoded label
  part at every level.
* **Selection decoder and group indicators.** Each coded child call also copies its slot label of
  `P = |PSG h j|` wires into a selection register (`CodedCall.gCopy`), decodes that register
  into `2^P` one-hot indicators (`CodedCall.gDecY`) and loads the `nGrp M q` group indicators
  of its bank from them by parity loads (`CodedCall.gLoad`); `CodedCall.circ` computes these in
  `CodedCall.gInd` and erases them with its reverse. `codedAffT`, `codedAffW` charge them to
  the constant coefficient `c`: `2 · 2^P` Toffoli gates (the term `2 · 2^{ly}` of
  `codedTcost`, which bounds the two runs of `gDecY`, `CodedCall.cost_gInd`,
  `CodedCall.tcount_circ`), and `2^P` indicator wires, the `P` wires of the selection register
  and `nGrp M q` group-indicator wires (`codedWcost`, `CodedCall.card_tmp`). `selDecT`, `selDecW`
  accumulate these charges over the tower, `selDecT_le_c`, `selDecW_le_c` show that they are
  at most `c`, and the sums obey the same bound, `b + selDecT D + 3 ≤ 41 · 2^{addrExp hc jc H}`
  and the same for `b + selDecW D` (`towerAffT_b_selDecT_le`, `towerAffW_b_selDecW_le`; the
  group indicators through `nGrp M q ≤ 2^P`, `nGrp_le_two_pow_PSG`). So the decoded-part
  indicators, the selection decoder and the group indicators together are one term of the sum
  in the address work with `C = 64/3`, and as `16 ≤ 64/3`, both displays hold with
  `C = 64/3` for these charges. The other terms of `c` (among them the per-slot constants
  `stepK`, `wstepK` and the base `leafBase` of the large leaf) are not bounded here.

At a schedule `S` with `S.OK` and for `H ≤ S.L` the exponent `addrExp` is the indicator
exponent `Bs` of `LInv`
(`addrExp_sched`), so the bounds take the form of `LInv.indT`, `LInv.indW`
(`towerAffT_b_le_sched`, `towerAffW_b_le_sched`, `towerAffT_b_selDecT_le_sched`,
`towerAffW_b_selDecW_le_sched`); `Count.Bs_le_hexp` bounds `Bs` at the root.
The unary decoder (`2^k − 1` Toffoli gates) and the parity load of the description are
`Circ.cost_decoder` and `Circ.listFn_parityLoad`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Count

open Node Call Prog LeafCall Tower Sec4

/-! ### Address count -/

/-- The decoded label wires a coded graded node level with shape `(h, j)` passes to its child,
when called with `lw`: `lw + 2 + |PSG h j| = lw + (2 (h + j) + 4)`. -/
lemma childLabel_eq (h j lw : ℕ) : lw + 2 + Fintype.card (PSG h j) = lw + (2 * (h + j) + 4) := by
  rw [card_PSG]; ring

/-- The decoded label wires added over a set `s` of levels. -/
def addrBits (hc jc : ℕ → ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, (2 * (hc i + jc i) + 4)

/-- **The address count** (`C = 16`): the label wires added over a set
of `k` levels carry exactly `16^k (∏ D_i)^2` values, `D_i = 2^{h_i + j_i}`. -/
theorem two_pow_addrBits (hc jc : ℕ → ℕ) (s : Finset ℕ) :
    (2 : ℝ) ^ addrBits hc jc s = 16 ^ s.card * (∏ i ∈ s, (2 : ℝ) ^ (hc i + jc i)) ^ 2 := by
  unfold addrBits
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [pow_add, ← pow_mul]
  norm_num
  ring

variable (bexp m nb : ℕ) {K : ℕ} {hc jc : ℕ → ℕ}

/-- **A tower node calls its child at `lw + 2(h + j) + 4` decoded wires** (non-Clifford count):
the node's cost is the graded-node cost of one coded child call, whose first term is the
child's cost at `lw + 2 + |PSG|` decoded wires (`codedTcost`, `childLabel_eq`). -/
lemma tower_node_tcost {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (lz lw : ℕ) :
    (tower bexp m nb (.node D S hM)).tcost lz lw =
      gnodeTcost (hc H) (jc H) (tower bexp m nb D).W (tower bexp m nb D).Dw
        (csOf (hc H)).length Unit (fun _ => S.R * S.qt)
        (codedTcost (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) lz (lw + 2) (Fintype.card (PSG (hc H) (jc H))))
        nb lz lw := by
  rfl

/-- **A tower node calls its child at `lw + 2(h + j) + 4` decoded wires** (width). -/
lemma tower_node_wcost {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (lz lw : ℕ) :
    (tower bexp m nb (.node D S hM)).wcost lz lw =
      gnodeWcost (hc H) (jc H) (tower bexp m nb D).W (tower bexp m nb D).Dw
        (csOf (hc H)).length
        (codedWcost (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) lz (lw + 2) (Fintype.card (PSG (hc H) (jc H))))
        nb lz lw := by
  rfl

/-- **The child's cost at its label** (non-Clifford count): a tower node's cost is the
graded-node cost of the child's cost at `lw + 2(h + j) + 4` decoded wires plus terms in which
the child enters only through its triple widths. -/
lemma tower_node_tcost_child {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (lz lw : ℕ) :
    (tower bexp m nb (.node D S hM)).tcost lz lw =
      gnodeTcost (hc H) (jc H) (tower bexp m nb D).W (tower bexp m nb D).Dw
        (csOf (hc H)).length Unit (fun _ => S.R * S.qt)
        ((tower bexp m nb D).tcost lz (lw + (2 * (hc H + jc H) + 4)) +
          (8 * (S.toCoded (towerTriple bexp m nb D)).qt * (S.toCoded (towerTriple bexp m nb D)).ng +
            (2 * (S.toCoded (towerTriple bexp m nb D)).R * (S.toCoded (towerTriple bexp m nb D)).qt
              + 1) * (2 * 2 ^ lz)) +
          ((S.toCoded (towerTriple bexp m nb D)).q * (S.toCoded (towerTriple bexp m nb D)).q +
            2 * (S.toCoded (towerTriple bexp m nb D)).q) *
            ∑ t, (12 * ((towerTriple bexp m nb D).toTriple.tw t : ℝ) +
              (2 * (towerTriple bexp m nb D).toTriple.tw t + 1) * (2 * 2 ^ lz)) +
          2 * (2 ^ (lw + 2) * 2 ^ Fintype.card (PSG (hc H) (jc H)) + 2 ^ lz +
            2 ^ Fintype.card (PSG (hc H) (jc H))))
        nb lz lw := by
  rw [tower_node_tcost, ← childLabel_eq]
  rfl

/-- **The child's cost at its label** (width). -/
lemma tower_node_wcost_child {H Tc wc : ℕ} (D : TD K hc jc H Tc wc) (S : SpecW Tc wc)
    (hM : S.M = Fintype.card (AltG (hc H) (jc H))) (lz lw : ℕ) :
    (tower bexp m nb (.node D S hM)).wcost lz lw =
      gnodeWcost (hc H) (jc H) (tower bexp m nb D).W (tower bexp m nb D).Dw
        (csOf (hc H)).length
        ((tower bexp m nb D).wcost lz (lw + (2 * (hc H + jc H) + 4)) +
          ∑ e, (4 * (tower bexp m nb D).width e : ℝ) +
          (6 * (S.toCoded (towerTriple bexp m nb D)).R * (S.toCoded (towerTriple bexp m nb D)).qt +
            2 * (S.toCoded (towerTriple bexp m nb D)).h * ((S.toCoded (towerTriple bexp m nb D)).qt +
              Nat.clog 2 (S.toCoded (towerTriple bexp m nb D)).R) +
            (S.toCoded (towerTriple bexp m nb D)).ng +
            nGrp (S.toCoded (towerTriple bexp m nb D)).M (S.toCoded (towerTriple bexp m nb D)).q +
            2 ^ (lw + 2) * 2 ^ Fintype.card (PSG (hc H) (jc H)) + 2 ^ lz +
            2 ^ Fintype.card (PSG (hc H) (jc H)) + Fintype.card (PSG (hc H) (jc H)) +
            (4 * ((S.toCoded (towerTriple bexp m nb D)).q * (S.toCoded (towerTriple bexp m nb D)).q +
              2 * (S.toCoded (towerTriple bexp m nb D)).q) + 2) *
              ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) + 6))
        nb lz lw := by
  rw [tower_node_wcost, ← childLabel_eq]
  rfl

/-- The decoded label wires of the level at depth `k` of a tower (the top at depth `0`) when the
top is called with `lw`: each node level passes `lw + 2 + |PSG h j|` to its child, the label of
its coded child call (`codedTcost`, `tower_node_tcost`). -/
def depthLabel : ∀ {H T w : ℕ}, TD K hc jc H T w → ℕ → ℕ → ℕ
  | _, _, _, .leaf _ _ _, _, lw => lw
  | _, _, _, .node _ _ _, 0, lw => lw
  | _, _, _, .node (H := H) D _ _, k + 1, lw =>
    depthLabel D k (lw + 2 + Fintype.card (PSG (hc H) (jc H)))

/-- **The address count of a tower at every depth**: the level at depth `k < H` of a tower of
height `H` receives `lw + Σ_{H−k ≤ i < H} (2(h_i + j_i) + 4)` decoded label wires (the `k`
levels above it have shapes `(hc i, jc i)`, `H − k ≤ i < H`; the large leaf is at depth
`H − 1`). -/
theorem depthLabel_eq : ∀ {H T w : ℕ} (D : TD K hc jc H T w) {k : ℕ} (_ : k < H) (lw : ℕ),
    depthLabel D k lw = lw + addrBits hc jc (Finset.Ico (H - k) H)
  | _, _, _, .leaf _ _ _, k, hk, lw => by
    obtain rfl : k = 0 := by omega
    simp [depthLabel, addrBits]
  | _, _, _, .node _ _ _, 0, _, lw => by simp [depthLabel, addrBits]
  | _, _, _, .node (H := H) D _ _, k + 1, hk, lw => by
    rw [depthLabel, depthLabel_eq D (by omega), childLabel_eq,
      show H + 1 - (k + 1) = H - k by omega]
    unfold addrBits
    rw [Finset.sum_Ico_succ_top (by omega)]
    ring

/-- **The address count** (`C = 16`) at depth `k < H` of a tower
of height `H`:
`2^{label} = 2^{lw} · 16^k ∏_{i} D_i^2` over the `k` levels above, `D_i = 2^{h_i + j_i}`. -/
theorem two_pow_depthLabel {H T w : ℕ} (D : TD K hc jc H T w) {k : ℕ} (hk : k < H) (lw : ℕ) :
    (2 : ℝ) ^ depthLabel D k lw =
      2 ^ lw * (16 ^ k * (∏ i ∈ Finset.Ico (H - k) H, (2 : ℝ) ^ (hc i + jc i)) ^ 2) := by
  rw [depthLabel_eq D hk, pow_add, two_pow_addrBits, Nat.card_Ico,
    show H - (H - k) = k by omega]

/-! ### Address work -/

/-- The indicator exponent of a tower of height `H`: `∑_{1 ≤ i < H} (h_i + 2(h_i + j_i) + 6)`
(the node levels at heights `2, …, H` have shapes `(hc 1, jc 1), …, (hc (H-1), jc (H-1))`). -/
def addrExp (hc jc : ℕ → ℕ) (H : ℕ) : ℕ := ∑ i ∈ Finset.Ico 1 H, (hc i + 2 * (hc i + jc i) + 6)

/-- `2^{addrExp} = ∏_{1 ≤ i < H} 64 s_i D_i^2` with `s_i = 2^{h_i}`, `D_i = 2^{h_i + j_i}`. -/
theorem two_pow_addrExp (hc jc : ℕ → ℕ) (H : ℕ) :
    (2 : ℝ) ^ addrExp hc jc H =
      ∏ i ∈ Finset.Ico 1 H, (64 * 2 ^ hc i * ((2 : ℝ) ^ (hc i + jc i)) ^ 2) := by
  unfold addrExp
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add]
  congr 1
  ring

lemma _root_.Graded.Tower.TD.one_le : ∀ {H T w : ℕ} (_ : TD K hc jc H T w), 1 ≤ H
  | _, _, _, .leaf _ _ _ => le_rfl
  | _, _, _, .node _ _ _ => by omega

lemma addrExp_succ {H : ℕ} (hH : 1 ≤ H) :
    addrExp hc jc (H + 1) = addrExp hc jc H + hc H + 2 * (hc H + jc H) + 6 := by
  unfold addrExp
  rw [Finset.sum_Ico_succ_top hH]
  ring

/-- **The indicator coefficient of the address work of every tower** (non-Clifford count):
`b + 3 ≤ 41 ∏_{1 ≤ i < H} 64 s_i D_i^2` (with the selection decoder: `towerAffT_b_selDecT_le`). -/
theorem towerAffT_b_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (towerAffT bexp m nb D).b + 3 ≤ 41 * 2 ^ addrExp hc jc H
  | _, _, _, .leaf _ _ _ => by
    show (38 : ℝ) + 3 ≤ 41 * 2 ^ addrExp hc jc 1
    simp [addrExp]; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffT_b_le D
    have hb := towerAffT_b_nonneg bexp m nb D
    show 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffT bexp m nb D).b + 8) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 36 + 3 ≤ _
    rw [addrExp_succ D.one_le, length_csOf, two_pow_PSG]
    push_cast
    have h3 : 41 * (2 : ℝ) ^ (addrExp hc jc H + hc H + 2 * (hc H + jc H) + 6) =
        16 * (2 ^ hc H * (4 * 4 ^ (hc H + jc H))) * (41 * 2 ^ addrExp hc jc H) := by
      rw [pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    obtain ⟨X, hX⟩ : ∃ X, X = (2 : ℝ) ^ hc H * (4 * 4 ^ (hc H + jc H)) := ⟨_, rfl⟩
    have h5 : (4 : ℝ) ≤ X := by
      rw [hX]
      have : (1 : ℝ) ≤ 4 ^ (hc H + jc H) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 2 ^ hc H := one_le_pow₀ (by norm_num)
      nlinarith
    have e1 : 3 * (2 : ℝ) ^ hc H * ((4 * (towerAffT bexp m nb D).b + 8) *
        (4 * 4 ^ (hc H + jc H))) + 36 + 3 =
        12 * X * (towerAffT bexp m nb D).b + 24 * X + 39 := by rw [hX]; ring
    rw [e1, ← hX]
    have hm := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ X by linarith)
    nlinarith

lemma towerAffW_b_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w), 0 ≤ (towerAffW bexp m nb D).b
  | _, _, _, .leaf ah al _ => by
    show (0 : ℝ) ≤ 10; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffW_b_nonneg D
    show 0 ≤ 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffW bexp m nb D).b + 4) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 9
    have : (0 : ℝ) ≤ (csOf (hc H)).length := Nat.cast_nonneg _
    positivity

/-- **The indicator coefficient of the address work of every tower** (width; with the selection
decoder and group indicators: `towerAffW_b_selDecW_le`). -/
theorem towerAffW_b_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (towerAffW bexp m nb D).b + 3 ≤ 41 * 2 ^ addrExp hc jc H
  | _, _, _, .leaf _ _ _ => by
    show (10 : ℝ) + 3 ≤ 41 * 2 ^ addrExp hc jc 1
    simp [addrExp]; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffW_b_le D
    have hb := towerAffW_b_nonneg bexp m nb D
    show 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffW bexp m nb D).b + 4) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 9 + 3 ≤ _
    rw [addrExp_succ D.one_le, length_csOf, two_pow_PSG]
    push_cast
    have h3 : 41 * (2 : ℝ) ^ (addrExp hc jc H + hc H + 2 * (hc H + jc H) + 6) =
        16 * (2 ^ hc H * (4 * 4 ^ (hc H + jc H))) * (41 * 2 ^ addrExp hc jc H) := by
      rw [pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    obtain ⟨X, hX⟩ : ∃ X, X = (2 : ℝ) ^ hc H * (4 * 4 ^ (hc H + jc H)) := ⟨_, rfl⟩
    have h5 : (4 : ℝ) ≤ X := by
      rw [hX]
      have : (1 : ℝ) ≤ 4 ^ (hc H + jc H) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 2 ^ hc H := one_le_pow₀ (by norm_num)
      nlinarith
    have e1 : 3 * (2 : ℝ) ^ hc H * ((4 * (towerAffW bexp m nb D).b + 4) *
        (4 * 4 ^ (hc H + jc H))) + 9 + 3 =
        12 * X * (towerAffW bexp m nb D).b + 12 * X + 12 := by rw [hX]; ring
    rw [e1, ← hX]
    have hm := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ X by linarith)
    nlinarith

/-- The address-work exponent is the address count of the node levels plus `h_i + 2` per level:
`2^{addrExp} = 2^{addrBits} ∏_{1 ≤ i < H} 4 s_i`. -/
lemma addrExp_eq_addrBits (H : ℕ) :
    addrExp hc jc H = addrBits hc jc (Finset.Ico 1 H) + ∑ i ∈ Finset.Ico 1 H, (hc i + 2) := by
  unfold addrExp addrBits
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The schedule -/

/-- **At a schedule `S` with `S.OK`, for `H ≤ S.L` the address-work exponent is the indicator
exponent `Bs` of `LInv`.** -/
theorem addrExp_sched {S : Sched} (hS : S.OK) {H : ℕ} (hH : H ≤ S.L) :
    addrExp S.hc (jcS S) H = Bs S H := by
  unfold addrExp Bs
  have hf : ∀ i ∈ Finset.Ico 1 H, S.hc i + 2 * (S.hc i + jcS S i) + 6 =
      S.f (S.L - 1 - i) + 2 * S.e (S.L - 1 - i) + 6 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [hc_jc hS (by omega)]
    unfold Sched.hc
    rw [if_pos (by omega)]
  rw [Finset.sum_congr rfl hf]
  apply Finset.sum_bij' (fun i _ => S.L - 1 - i) (fun jd _ => S.L - 1 - jd)
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro jd hj; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; omega
  · intro jd hj; rw [Finset.mem_Ico] at hj; omega
  · intro i hi; rfl

/-- The indicator coefficient of the address work at a schedule `S` with `S.OK`, for every tower
of height `H ≤ S.L` with the schedule's shapes, in the form of `LInv.indT`. -/
theorem towerAffT_b_le_sched {S : Sched} (hS : S.OK) {H T w : ℕ} (hH : H ≤ S.L)
    (D : TD K S.hc (jcS S) H T w) : (towerAffT bexp m nb D).b + 3 ≤ 41 * 2 ^ Bs S H := by
  rw [← addrExp_sched hS hH]; exact towerAffT_b_le bexp m nb D

/-- The indicator coefficient of the address work at a schedule `S` with `S.OK`, for every tower
of height `H ≤ S.L` with the schedule's shapes, in the form of `LInv.indW`. -/
theorem towerAffW_b_le_sched {S : Sched} (hS : S.OK) {H T w : ℕ} (hH : H ≤ S.L)
    (D : TD K S.hc (jcS S) H T w) : (towerAffW bexp m nb D).b + 3 ≤ 41 * 2 ^ Bs S H := by
  rw [← addrExp_sched hS hH]; exact towerAffW_b_le bexp m nb D

/-! ### The selection decoder and the group indicators, for every tower -/

/-- The constant part `stepK` of one time slot is nonnegative. -/
private lemma stepK_nonneg (h j : ℕ) (CW : Type) [Fintype CW] [DecidableEq CW] : 0 ≤ stepK h j CW := by
  unfold stepK tcLam; positivity

/-- The constant part `wstepK` of one time slot is nonnegative. -/
private lemma wstepK_nonneg (h j : ℕ) (CW : Type) [Fintype CW] [DecidableEq CW] :
    0 ≤ wstepK h j CW := by
  unfold wstepK wcLam; positivity

/-- For `q > 0` and `M = |AltG h j|`, the number of groups of a bank is at most
`2^{|PSG h j|}` (proof: `nGrp M q ≤ M = 2^{h + 2j} ≤ 4 · 4^{h + j}`). -/
lemma nGrp_le_two_pow_PSG {h j M q : ℕ} (hq : 0 < q) (hM : M = Fintype.card (AltG h j)) :
    (nGrp M q : ℝ) ≤ 2 ^ Fintype.card (PSG h j) := by
  have h1 : nGrp M q ≤ M := Bank.nblk_le_of_le (Nat.mul_pos hq hq)
    (Nat.le_mul_of_pos_left M (Nat.mul_pos hq hq))
  have h2 : M ≤ 2 ^ Fintype.card (PSG h j) := by
    rw [hM, card_AltG, card_PSG]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans h2

/-- **The selection-decoder charge of a tower** (non-Clifford count). At the large leaf `0`;
at a node level with shape `(h, j)`, `3 · 2^h` coded child calls, each with the child's charge
and the `2 · 2^{|PSG h j|}` Toffoli gates of the term `2 · 2^{ly}`, `ly = |PSG h j|`, of
`codedTcost`, which bounds the decoder `CodedCall.gDecY` of the selection register (the copy of
the slot label), computed in `CodedCall.gInd` and erased by its reverse (`CodedCall.cost_gInd`,
`CodedCall.tcount_circ`). `codedAffT` charges it to the constant coefficient `c`. -/
noncomputable def selDecT : ∀ {H T w : ℕ}, TD K hc jc H T w → ℝ
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node (H := H) D _ _ =>
    3 * ((csOf (hc H)).length : ℝ) * (selDecT D + 2 * 2 ^ Fintype.card (PSG (hc H) (jc H)))

/-- **The selection-decoder and group-indicator charge of a tower** (width). At the large leaf
`0`; at a node level with shape `(h, j)` and bank specification `S`, `3 · 2^h` coded child
calls, each with the child's charge and the terms `2^{ly} + ly + nGrp S.M S.q`,
`ly = |PSG h j|`, of `codedWcost`: the `2^{|PSG h j|}` one-hot indicators of the selection
register, its `|PSG h j|` wires (the copy of the slot label) and the `nGrp S.M S.q` group
indicators (`CodedCall.card_tmp`). `codedAffW` charges them to the constant coefficient `c`. -/
noncomputable def selDecW : ∀ {H T w : ℕ}, TD K hc jc H T w → ℝ
  | _, _, _, .leaf _ _ _ => 0
  | _, _, _, .node (H := H) D S _ =>
    3 * ((csOf (hc H)).length : ℝ) * (selDecW D + 2 ^ Fintype.card (PSG (hc H) (jc H)) +
      Fintype.card (PSG (hc H) (jc H)) + nGrp S.M S.q)

lemma selDecT_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w), 0 ≤ selDecT D
  | _, _, _, .leaf _ _ _ => le_rfl
  | _, _, _, .node (H := H) D _ _ => by
    have ih := selDecT_nonneg D
    show 0 ≤ 3 * ((csOf (hc H)).length : ℝ) *
      (selDecT D + 2 * 2 ^ Fintype.card (PSG (hc H) (jc H)))
    exact mul_nonneg (by positivity) (add_nonneg ih (by positivity))

lemma selDecW_nonneg : ∀ {H T w : ℕ} (D : TD K hc jc H T w), 0 ≤ selDecW D
  | _, _, _, .leaf _ _ _ => le_rfl
  | _, _, _, .node (H := H) D S _ => by
    have ih := selDecW_nonneg D
    show 0 ≤ 3 * ((csOf (hc H)).length : ℝ) * (selDecW D + 2 ^ Fintype.card (PSG (hc H) (jc H)) +
      Fintype.card (PSG (hc H) (jc H)) + nGrp S.M S.q)
    exact mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (add_nonneg ih (by positivity)) (by positivity)) (by positivity))

/-- **The selection decoder is charged to `c`** (non-Clifford count): for every tower,
`selDecT D` is at most the constant coefficient of `towerAffT`. -/
theorem selDecT_le_c : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    selDecT D ≤ (towerAffT bexp m nb D).c
  | _, _, _, .leaf ah al _ => by
    show (0 : ℝ) ≤ (leafAffT bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al).c
    unfold leafAffT leafBase stepK tcLam libK
    positivity
  | _, _, _, .node (H := H) D S hM => by
    have ih := selDecT_le_c D
    have hn : (0 : ℝ) ≤ ((csOf (hc H)).length : ℝ) := Nat.cast_nonneg _
    have key : selDecT D + 2 * 2 ^ Fintype.card (PSG (hc H) (jc H)) ≤
        (codedAffT (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) (towerAffT bexp m nb D)
          (Fintype.card (PSG (hc H) (jc H)))).c := by
      unfold codedAffT
      dsimp only
      have hs : (0 : ℝ) ≤ ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h8 : (0 : ℝ) ≤ 8 * (S.qt : ℝ) * (S.ng : ℝ) := by positivity
      have h12 : (0 : ℝ) ≤ 12 * ((S.q : ℝ) * S.q + 2 * S.q) *
          ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) := mul_nonneg (by positivity) hs
      linarith
    show 3 * ((csOf (hc H)).length : ℝ) * (selDecT D + 2 * 2 ^ Fintype.card (PSG (hc H) (jc H)))
      ≤ (nodeAffT (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffT bexp m nb D)).c
    unfold nodeAffT
    dsimp only
    have h1 := stepK_nonneg (hc H) (jc H) (tower bexp m nb D).W
    have h2 := libK_nonneg (hc H) (jc H) (tower bexp m nb D).Dw nb
    have h3 : (0 : ℝ) ≤ (((S.R * S.qt : ℕ)) : ℝ) := Nat.cast_nonneg _
    have hk := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 3 * (csOf (hc H)).length)
    nlinarith [mul_nonneg hn h1, mul_nonneg hn h3]

/-- **The selection decoder and the group indicators are charged to `c`** (width): for every tower,
`selDecW D` is at most the constant coefficient of `towerAffW`. -/
theorem selDecW_le_c : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    selDecW D ≤ (towerAffW bexp m nb D).c
  | _, _, _, .leaf ah al _ => by
    show (0 : ℝ) ≤ (leafAffW bexp m K (hc 0) (jc 0) (csOf (hc 0)) nb ah al).c
    unfold leafAffW wstepK wcLam libK
    positivity
  | _, _, _, .node (H := H) D S hM => by
    have ih := selDecW_le_c D
    have hn : (0 : ℝ) ≤ ((csOf (hc H)).length : ℝ) := Nat.cast_nonneg _
    have key : selDecW D + 2 ^ Fintype.card (PSG (hc H) (jc H)) +
        Fintype.card (PSG (hc H) (jc H)) + nGrp S.M S.q ≤
        (codedAffW (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) (towerAffW bexp m nb D)
          (Fintype.card (PSG (hc H) (jc H)))).c := by
      unfold codedAffW
      dsimp only
      have hs : (0 : ℝ) ≤ ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hw : (0 : ℝ) ≤ ∑ e, (4 * (tower bexp m nb D).width e : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h6 : (0 : ℝ) ≤ 6 * (S.R : ℝ) * S.qt + 2 * S.h * (S.qt + Nat.clog 2 S.R) + S.ng := by
        positivity
      have h4 : (0 : ℝ) ≤ (4 * ((S.q : ℝ) * S.q + 2 * S.q) + 2) *
          ∑ t, ((towerTriple bexp m nb D).toTriple.tw t : ℝ) := mul_nonneg (by positivity) hs
      linarith
    show 3 * ((csOf (hc H)).length : ℝ) * (selDecW D + 2 ^ Fintype.card (PSG (hc H) (jc H)) +
        Fintype.card (PSG (hc H) (jc H)) + nGrp S.M S.q)
      ≤ (nodeAffW (tower bexp m nb D) (towerTriple bexp m nb D).toTriple
          (S.toCoded (towerTriple bexp m nb D)) (hc H) (jc H) nb (towerAffW bexp m nb D)).c
    unfold nodeAffW
    dsimp only
    have h1 := wstepK_nonneg (hc H) (jc H) (tower bexp m nb D).W
    have h2 := libK_nonneg (hc H) (jc H) (tower bexp m nb D).Dw nb
    have hk := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 3 * (csOf (hc H)).length)
    nlinarith [mul_nonneg hn h1]

/-- **The address work of every tower with the selection decoder** (non-Clifford count): the
indicator coefficient of `towerAffT` plus the selection decoder charge `selDecT D` (which
`selDecT_le_c` places in the constant coefficient) satisfies
`b + selDecT D + 3 ≤ 41 ∏_{1 ≤ i < H} 64 s_i D_i^2`. -/
theorem towerAffT_b_selDecT_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (towerAffT bexp m nb D).b + selDecT D + 3 ≤ 41 * 2 ^ addrExp hc jc H
  | _, _, _, .leaf _ _ _ => by
    show (38 : ℝ) + 0 + 3 ≤ 41 * 2 ^ addrExp hc jc 1
    simp [addrExp]; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffT_b_selDecT_le D
    have hb := towerAffT_b_nonneg bexp m nb D
    have hs := selDecT_nonneg D
    show 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffT bexp m nb D).b + 8) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 36 + 3 * ((csOf (hc H)).length : ℝ) *
      (selDecT D + 2 * 2 ^ Fintype.card (PSG (hc H) (jc H))) + 3 ≤ _
    rw [addrExp_succ D.one_le, length_csOf, two_pow_PSG]
    push_cast
    have h3 : 41 * (2 : ℝ) ^ (addrExp hc jc H + hc H + 2 * (hc H + jc H) + 6) =
        16 * (2 ^ hc H * (4 * 4 ^ (hc H + jc H))) * (41 * 2 ^ addrExp hc jc H) := by
      rw [pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    obtain ⟨n, hn⟩ : ∃ n, n = (2 : ℝ) ^ hc H := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (4 : ℝ) * 4 ^ (hc H + jc H) := ⟨_, rfl⟩
    have hn1 : (1 : ℝ) ≤ n := hn ▸ one_le_pow₀ (by norm_num)
    have hY4 : (4 : ℝ) ≤ Y := by
      have : (1 : ℝ) ≤ 4 ^ (hc H + jc H) := one_le_pow₀ (by norm_num)
      rw [hY]; linarith
    rw [← hn, ← hY]
    have hX : 4 ≤ n * Y := by nlinarith
    have hns : 3 * n * selDecT D ≤ 12 * (n * Y) * selDecT D := by
      nlinarith [mul_nonneg hs (by nlinarith : (0 : ℝ) ≤ n * Y - n)]
    have hm := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ n * Y by linarith)
    nlinarith

/-- **The address work of every tower with the selection decoder and the group indicators** (width):
the indicator coefficient of `towerAffW` plus the selection-indicator, selection-register and
group-indicator charge `selDecW D` (which `selDecW_le_c` places in the constant coefficient)
satisfies `b + selDecW D + 3 ≤ 41 ∏_{1 ≤ i < H} 64 s_i D_i^2`. -/
theorem towerAffW_b_selDecW_le : ∀ {H T w : ℕ} (D : TD K hc jc H T w),
    (towerAffW bexp m nb D).b + selDecW D + 3 ≤ 41 * 2 ^ addrExp hc jc H
  | _, _, _, .leaf _ _ _ => by
    show (10 : ℝ) + 0 + 3 ≤ 41 * 2 ^ addrExp hc jc 1
    simp [addrExp]; norm_num
  | _, _, _, .node (H := H) D S hM => by
    have ih := towerAffW_b_selDecW_le D
    have hb := towerAffW_b_nonneg bexp m nb D
    have hs := selDecW_nonneg D
    have hg := nGrp_le_two_pow_PSG S.hq hM
    have hP : (Fintype.card (PSG (hc H) (jc H)) : ℝ) ≤ 2 ^ Fintype.card (PSG (hc H) (jc H)) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    show 3 * ((csOf (hc H)).length : ℝ) * ((4 * (towerAffW bexp m nb D).b + 4) *
      2 ^ Fintype.card (PSG (hc H) (jc H))) + 9 + 3 * ((csOf (hc H)).length : ℝ) *
      (selDecW D + 2 ^ Fintype.card (PSG (hc H) (jc H)) + Fintype.card (PSG (hc H) (jc H)) +
        nGrp S.M S.q) + 3 ≤ _
    rw [addrExp_succ D.one_le, length_csOf]
    rw [two_pow_PSG] at hg hP ⊢
    push_cast
    have h3 : 41 * (2 : ℝ) ^ (addrExp hc jc H + hc H + 2 * (hc H + jc H) + 6) =
        16 * (2 ^ hc H * (4 * 4 ^ (hc H + jc H))) * (41 * 2 ^ addrExp hc jc H) := by
      rw [pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
    rw [h3]
    obtain ⟨n, hn⟩ : ∃ n, n = (2 : ℝ) ^ hc H := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (4 : ℝ) * 4 ^ (hc H + jc H) := ⟨_, rfl⟩
    have hn1 : (1 : ℝ) ≤ n := hn ▸ one_le_pow₀ (by norm_num)
    have hY4 : (4 : ℝ) ≤ Y := by
      have : (1 : ℝ) ≤ 4 ^ (hc H + jc H) := one_le_pow₀ (by norm_num)
      rw [hY]; linarith
    rw [← hY] at hg hP
    rw [← hn, ← hY]
    have hX : 4 ≤ n * Y := by nlinarith
    have hns : 3 * n * selDecW D ≤ 12 * (n * Y) * selDecW D := by
      nlinarith [mul_nonneg hs (by nlinarith : (0 : ℝ) ≤ n * Y - n)]
    have hm := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ n * Y by linarith)
    have hgP := mul_le_mul_of_nonneg_left (add_le_add hP hg) (show (0 : ℝ) ≤ 3 * n by linarith)
    nlinarith

/-- The address work with the selection decoder at a schedule `S` with `S.OK`, for every tower
of height `H ≤ S.L` with the schedule's shapes, in the form of `LInv.indT`. -/
theorem towerAffT_b_selDecT_le_sched {S : Sched} (hS : S.OK) {H T w : ℕ} (hH : H ≤ S.L)
    (D : TD K S.hc (jcS S) H T w) :
    (towerAffT bexp m nb D).b + selDecT D + 3 ≤ 41 * 2 ^ Bs S H := by
  rw [← addrExp_sched hS hH]; exact towerAffT_b_selDecT_le bexp m nb D

/-- The address work with the selection decoder and the group indicators at a schedule `S` with
`S.OK`, for every tower of height `H ≤ S.L` with the schedule's shapes, in the form of
`LInv.indW`. -/
theorem towerAffW_b_selDecW_le_sched {S : Sched} (hS : S.OK) {H T w : ℕ} (hH : H ≤ S.L)
    (D : TD K S.hc (jcS S) H T w) :
    (towerAffW bexp m nb D).b + selDecW D + 3 ≤ 41 * 2 ^ Bs S H := by
  rw [← addrExp_sched hS hH]; exact towerAffW_b_selDecW_le bexp m nb D

end Count

end Graded
