import GradedSynthesis.Gen.InvLaySlot
import GradedSynthesis.Gen.InvCostI

/-!
# The per-call costs of the counted ranks of an invocation (Theorem 2.2)

The costs of the counted rank functions `irkN N` of the wires of an invocation
(Gen/InvLaySlot.lean) when the numbers of the invocation lie below `2 ^ Z` (`IWN.sz N < 2 ^ Z`):
every field computes the offsets (`offC_cost_le`: at most `(4 Z + 97) cB Z`) and then the rank.

* `roVR_cost_le`, `roPlR_cost_le`, **`chPlR_cost_le`**: the placements of the time slots (at most
  `3`, `5` and `19` operations of size `Z`); `cwN_sz_le`: the numbers of the colour circuits are
  bounded by those of the invocation;
* `irkN_md_cost`, …, `irkN_chPl_cost`, `irkN_roV_cost`: the field costs, on arguments in range;
* **`irkN_cost`**: the per-call bounds `InvG.IRk.Cost … ((4 Z + 142) cB Z)` for the sizes
  `IWN.of P h Lr Lc Li Scc`;
* `irkN_roV_bound`, **`irkN_hcr`**: the placement of the wires of a child call (`callGR` with
  `(irkN N).roV` and the compact addresses, then `(irkN N).chPl i`) costs at most
  `(8 Z + 254) cB Z + cad` on the ranks of the child call's wires (in the form
  `16 cB Z + ((4 Z + 97) cB Z + 3 cB Z) + cad + ((4 Z + 97) cB Z + 45 cB Z)`);
* **`chCallR_val`**: the composite placement computes `f ∘ chPl i ∘ callG (roV …) (P.eIn h hT) d`.
-/

set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Round Graded.Prog Graded.Supply Graded.Bank

/-! ### The costs of the placements of the time slots -/

section Cost

variable {Z : ℕ} {N : IWN} {O : IWO}

/-- The thresholds of the read-only region of the colour circuits lie below its size. -/
lemma nLabV_le_nRoV (N : IWN) : (IWO.ofN N).nLabV ≤ (IWO.ofN N).nLabVI ∧
    (IWO.ofN N).nLabVI ≤ (IWO.ofN N).nRoV := by
  have e1 : (IWO.ofN N).nLabVI = (IWO.ofN N).nLabV + (2 ^ N.Lr + 2 ^ N.Lc) := rfl
  have e2 : (IWO.ofN N).nRoV = (IWO.ofN N).nLabVI +
      2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) + 2 ^ N.Lc * (N.pl.w + N.pl.w + 1) +
      (N.pl.w + N.pl.w + 1) + 1 := rfl
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  omega

/-- The embedding of the child call's read-only region: a comparison, a test and a
difference. -/
theorem roVR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (r : ℕ) (hr : r < 2 ^ Z) :
    (roVR O r).cost ≤ 3 * cB Z := by
  have h1 := (le_thr N).2
  have h2 := card_le_sz N
  have h3 := nLabV_le_nRoV N
  have g31 := card_ge N
  subst hO
  simp only [roVR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, eqN_cost, eqN_val,
    subC_cost, cost_pure, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

/-- The read-only region of the colour circuit: at most three comparisons, a difference and a
sum. -/
theorem roPlR_cost_le (hO : O = IWO.ofN N) (hP : N.sz < 2 ^ Z) (r : ℕ) (hr : r < 2 ^ Z) :
    (roPlR O r).cost ≤ 5 * cB Z := by
  have h1 := (le_thr N).2
  have h2 := card_le_sz N
  have h3 := nLabV_le_nRoV N
  have h4 := le_li N
  have h5 := le_gW N
  have h6 := le_nLab N
  have p0 := Nat.two_pow_pos N.Lr
  subst hO
  simp only [roPlR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val,
    addN_cost, cost_pure, decide_eq_true_eq]
  split_ifs <;> cn_bounds <;> omega

/-- **The colour wires of a time slot are at most as many as the wires of the invocation**: the
size of the numbers of the colour circuits is at most the size of the numbers of the invocation
when each bundle of the supply's destination pairs has at most `H` triples. -/
theorem cwN_sz_le (N : IWN) (hH : N.pl.nb ≤ N.pl.H) :
    (N.cwN (IWO.ofN N).nRoV).sz ≤ N.sz := by
  have e := card_sum N
  have e4 : (IWO.ofN N).nRoV = N.Lr + (N.Lc + (N.Li + (N.pl.g + N.pl.k))) +
      (2 ^ N.Lr + 2 ^ N.Lc) + 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1) +
      2 ^ N.Lc * (N.pl.w + N.pl.w + 1) + (N.pl.w + N.pl.w + 1) + 1 := rfl
  have es : N.sz = (IWO.ofN N).card + (2 ^ N.Li + (2 ^ N.pl.hc + (N.pl.H + (N.pl.Rb +
      (N.pl.nb + (3 * (N.pl.w + N.pl.w) + ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) *
        (N.pl.w + N.pl.w) + (N.pl.H * (N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) + 8)))))))) := rfl
  have d5 : N.pl.nY = N.pl.H * (3 * (N.pl.w + N.pl.w)) +
      N.pl.H * ((N.pl.q * N.pl.q + (N.pl.q + N.pl.q)) * (N.pl.w + N.pl.w)) := rfl
  have d1 : N.pl.nWN = 3 + (N.pl.hc + N.pl.jc + N.pl.nCW) := rfl
  have d9 : N.pl.nPc = 2 + (29 + ((1 + 2 * N.pl.hc) + (1 + N.pl.nWN))) := rfl
  have m1 : N.pl.nb * (3 * (N.pl.w + N.pl.w)) ≤ N.pl.H * (3 * (N.pl.w + N.pl.w)) :=
    Nat.mul_le_mul_right _ hH
  have m2 : N.pl.nb * (3 * (N.pl.w + N.pl.w)) = 3 * (N.pl.nb * (N.pl.w + N.pl.w)) := by ring
  have p0 := Nat.two_pow_pos N.Lr
  have p1 := Nat.two_pow_pos N.Lc
  have p2 := Nat.two_pow_pos N.Li
  have p3 := Nat.two_pow_pos (N.Li + (N.pl.g + N.pl.k))
  have p4 := Nat.two_pow_pos N.pl.hc
  simp only [CWgN.sz, CWgN.card, CWgN.l1o, CWgN.pp, CWgN.wn, CWgN.wq, CWgN.dq, IWN.cwN]
  omega

/-- The offsets of the colour wires, block after block. -/
lemma cwgO_chain (P : CWgN) : (CWgO.ofN P).md4 = (CWgO.ofN P).nRo + 4 ∧
    (CWgO.ofN P).nd = (CWgO.ofN P).nRo + 6 ∧ (CWgO.ofN P).nd ≤ (CWgO.ofN P).pp ∧
    (CWgO.ofN P).mu = (CWgO.ofN P).pp + P.nSc ∧ (CWgO.ofN P).rs = (CWgO.ofN P).mu + 2 ∧
    (CWgO.ofN P).l1 = (CWgO.ofN P).rs + 3 * (P.nb * (P.wr + P.wr)) ∧
    (CWgO.ofN P).l1 + ((6 + P.n1) + ((1 + P.n2) + (1 + P.n3))) = P.card ∧
    (CWgO.ofN P).ww = P.wr + P.wr ∧ (CWgO.ofN P).blk = P.nb * (P.wr + P.wr) ∧
    P.card + P.nb + (P.wr + P.wr) + 8 = P.sz := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · show P.nRo + 6 ≤ P.pp
    simp only [CWgN.pp]
    omega
  · show P.l1o = P.pp + P.nSc + 2 + 3 * (P.nb * (P.wr + P.wr))
    simp only [CWgN.l1o]
    omega

/-- **The placement of the colour wires of time slot `i`**: at most seven comparisons and, for
the resources, the decomposition of the rank (two quotients and two remainders), the triple of
the bundle and the stored register. -/
theorem chPlR_cost_le (hO : O = IWO.ofN N) {O' : CWgO}
    (hO' : O' = CWgO.ofN (N.cwN (IWO.ofN N).nRoV)) (hP : N.sz < 2 ^ Z)
    (hH : N.pl.nb * 2 ^ N.pl.hc ≤ N.pl.H) (i r : ℕ) (hi : i < 2 ^ N.pl.hc) (hr : r < 2 ^ Z) :
    (chPlR O O' i r).cost ≤ 19 * cB Z := by
  have p4 := Nat.two_pow_pos N.pl.hc
  have hnb : N.pl.nb ≤ N.pl.H := le_trans (Nat.le_mul_of_pos_right _ p4) hH
  have hQ := cwN_sz_le N hnb
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := cwgO_chain (N.cwN (IWO.ofN N).nRoV)
  rw [← hO'] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have c0 := roPlR_cost_le hO hP r hr
  obtain ⟨hcd, -, hhc, hH', -, hnb', -⟩ := szFacts hP
  have hc1 := le_per N
  have hc2 := le_nod N
  have hc3 := le_ch N
  have hc4 := le_pc N
  have hc5 := card_le_sz N
  have hd : N.pl.nPc = 2 + (29 + ((1 + 2 * N.pl.hc) + (1 + N.pl.nWN))) := rfl
  have eNb : O.nb = N.pl.nb := by rw [hO]; rfl
  rw [← hO] at hc1 hc2 hc3 hc4 hc5 hcd
  simp only [IWN.cwN] at hQ g4 g6 g7 g8 g9 g10
  unfold chPlR
  simp only [cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, eqN_cost, eqN_val, subC_cost,
    subC_val, addN_cost, addN_val, divC_cost, divC_val, modC_cost, modC_val, cost_pure,
    decide_eq_true_eq]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · cn_bounds
    omega
  · cn_bounds
    omega
  · cn_bounds
    omega
  · cn_bounds
    omega
  · cn_bounds
    omega
  · cn_bounds
    omega
  · cn_bounds
    omega
  · -- the resources of call `d`, bundle `b`
    have hb0 : 0 < N.pl.nb * (N.pl.w + N.pl.w) := by omega
    have hw : 0 < N.pl.w + N.pl.w := Nat.pos_of_mul_pos_left hb0
    have hs3 : r - O'.rs < (N.pl.w + N.pl.w) * N.pl.nb * 3 := by
      have : (N.pl.w + N.pl.w) * N.pl.nb * 3 = 3 * (N.pl.nb * (N.pl.w + N.pl.w)) := by ring
      omega
    have hm : (r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) < (N.pl.w + N.pl.w) * N.pl.nb := by
      rw [Nat.mul_comm (N.pl.w + N.pl.w)]; exact Nat.mod_lt _ hb0
    have hb : (r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) / (N.pl.w + N.pl.w) < N.pl.nb :=
      Nat.div_lt_of_lt_mul hm
    have hd3 : (r - O'.rs) / (N.pl.nb * (N.pl.w + N.pl.w)) < 3 := by
      apply Nat.div_lt_of_lt_mul
      have : N.pl.nb * (N.pl.w + N.pl.w) * 3 = (N.pl.w + N.pl.w) * N.pl.nb * 3 := by ring
      omega
    have hk : (r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) % (N.pl.w + N.pl.w) <
        N.pl.w + N.pl.w := Nat.mod_lt _ hw
    have m1 := Nat.mod_le (r - O'.rs) (N.pl.nb * (N.pl.w + N.pl.w))
    have m2 := Nat.div_le_self ((r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w))) (N.pl.w + N.pl.w)
    have m3 := Nat.div_le_self (r - O'.rs) (N.pl.nb * (N.pl.w + N.pl.w))
    have hi' : N.pl.nb * i + N.pl.nb ≤ N.pl.H := by
      have : N.pl.nb * (i + 1) ≤ N.pl.nb * 2 ^ N.pl.hc := Nat.mul_le_mul_left _ hi
      have e : N.pl.nb * (i + 1) = N.pl.nb * i + N.pl.nb := by ring
      omega
    rw [eNb, g8, g9]
    have t1 := Level.RRev.trGR_cost_le (Z := Z) N.pl.nb i
      ((r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) / (N.pl.w + N.pl.w)) (by omega) (by omega)
      (by omega) (by omega)
    have t2 := yIR_cost_le hO hP
      (Level.RRev.trGR N.pl.nb i
        ((r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) / (N.pl.w + N.pl.w))).val
      ((r - O'.rs) / (N.pl.nb * (N.pl.w + N.pl.w)))
      ((r - O'.rs) % (N.pl.nb * (N.pl.w + N.pl.w)) % (N.pl.w + N.pl.w))
      (by show N.pl.nb * i + _ < N.pl.H; omega) hd3 hk
    cn_bounds
    omega
  · cn_bounds
    omega

end Cost

/-! ### The costs of the fields of `irkN` -/

section Fields

variable {Z : ℕ} {N : IWN}

/-- Every field computes the offsets first: `(4 Z + 97) cB Z` (`offC_cost_le`). -/
lemma irkN_bind_cost (hP : N.sz < 2 ^ Z) (f : IWO → Cnt ℕ) {c : ℕ}
    (hf : (f (IWO.ofN N)).cost ≤ c) :
    (do let O ← offC N; f O).cost ≤ (4 * Z + 97) * cB Z + c := by
  rw [cost_bind, offC_val]
  exact Nat.add_le_add (offC_cost_le hP) hf

theorem irkN_md_cost (hP : N.sz < 2 ^ Z) (i : ℕ) (hi : i < 2) :
    ((irkN N).md i).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (mdR_cost_le rfl hP i hi)

theorem irkN_en_cost (hP : N.sz < 2 ^ Z) : (irkN N).en.cost ≤ (4 * Z + 97) * cB Z + 0 :=
  irkN_bind_cost hP _ (le_of_eq rfl)

theorem irkN_yi_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2 ^ Z) :
    ((irkN N).yi k).cost ≤ (4 * Z + 97) * cB Z + 4 * cB Z :=
  irkN_bind_cost hP _ (yiChR_cost_le rfl hP k hk)

theorem irkN_iR_cost (hP : N.sz < 2 ^ Z) (a : ℕ) (ha : a < 2 ^ N.Lr) :
    ((irkN N).iR a).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (iRIR_cost_le rfl hP a ha)

theorem irkN_e_cost (hP : N.sz < 2 ^ Z) (b : ℕ) (hb : b < 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) :
    ((irkN N).e b).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (eWR_cost_le rfl hP b hb)

theorem irkN_g_cost (hP : N.sz < 2 ^ Z) (p : ℕ)
    (hp : p < 2 ^ N.Lr * 2 ^ (N.Li + (N.pl.g + N.pl.k) + 1)) :
    ((irkN N).g p).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (gWR_cost_le rfl hP p hp)

theorem irkN_reg_cost (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < 2 ^ Z) :
    ((irkN N).reg x).cost ≤ (4 * Z + 97) * cB Z + 5 * cB Z :=
  irkN_bind_cost hP _ (ulayER_cost_le rfl hP x hx)

theorem irkN_pks_cost (hP : N.sz < 2 ^ Z) (s : ℕ) (hs : s < N.pl.nEw + (N.pl.nEw + N.pl.nB)) :
    ((irkN N).pks s).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (ulayFR_cost_le rfl hP s hs)

theorem irkN_r_cost (hP : N.sz < 2 ^ Z) (i : ℕ) (hi : i < N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w) :
    ((irkN N).r i).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (rWR_cost_le rfl hP i hi)

theorem irkN_gB_cost (hP : N.sz < 2 ^ Z) (j : ℕ) (hj : j < N.pl.g) :
    ((irkN N).gB j).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (ulayGBR_cost_le rfl hP j hj)

theorem irkN_eB_cost (hP : N.sz < 2 ^ Z) (j : ℕ) (hj : j < N.pl.k) :
    ((irkN N).eB j).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (ulayEBR_cost_le rfl hP j hj)

theorem irkN_iG_cost (hP : N.sz < 2 ^ Z) (p : ℕ) (hp : p < 2 ^ N.Lr * 2 ^ N.Li) :
    ((irkN N).iG p).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (iGR_cost_le rfl hP p hp)

theorem irkN_iC_cost (hP : N.sz < 2 ^ Z) (c : ℕ) (hc : c < 2 ^ N.Lc) :
    ((irkN N).iC c).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (iCR_cost_le rfl hP c hc)

theorem irkN_wd_cost (hP : N.sz < 2 ^ Z) (ck : ℕ)
    (hck : ck < 2 ^ N.Lc * (N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1)) :
    ((irkN N).wd ck).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (wdIR_cost_le rfl hP ck hck)

theorem irkN_ax_cost (hP : N.sz < 2 ^ Z) : (irkN N).ax.cost ≤ (4 * Z + 97) * cB Z + 0 :=
  irkN_bind_cost hP _ (le_of_eq rfl)

theorem irkN_tg_cost (hP : N.sz < 2 ^ Z) (k : ℕ)
    (hk : k < N.pl.Rb * N.pl.w + N.pl.Rb * N.pl.w + 1) :
    ((irkN N).tg k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (tgCR_cost_le rfl hP k hk)

theorem irkN_tg0_cost (hP : N.sz < 2 ^ Z) : (irkN N).tg0.cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (tgC₀R_cost_le rfl hP)

theorem irkN_q4_cost (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nCX) :
    ((irkN N).q4 x).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (q4WR_cost_le rfl hP x hx)

theorem irkN_anS_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 5) :
    ((irkN N).anS k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (anSWR_cost_le rfl hP k hk)

theorem irkN_anG_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2) :
    ((irkN N).anG k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (anGWR_cost_le rfl hP k hk)

theorem irkN_wmu_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < 2) :
    ((irkN N).wmu k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (wμR_cost_le rfl hP k hk)

theorem irkN_wsd_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.pl.nrS) :
    ((irkN N).wsd k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (wsdR_cost_le rfl hP k hk)

theorem irkN_wsc_cost (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < N.pl.nSw) :
    ((irkN N).wsc x).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (wscR_cost_le rfl hP x hx)

theorem irkN_dat_cost (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < (N.pl.hc + N.pl.jc) + N.pl.nCD) :
    ((irkN N).dat x).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (datR_cost_le rfl hP x hx)

theorem irkN_swd_cost (hP : N.sz < 2 ^ Z) (ck : ℕ) (hck : ck < 2 ^ N.Lc * N.pl.nrS) :
    ((irkN N).swd ck).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (swdR_cost_le rfl hP ck hck)

theorem irkN_sax_cost (hP : N.sz < 2 ^ Z) : (irkN N).sax.cost ≤ (4 * Z + 97) * cB Z + 0 :=
  irkN_bind_cost hP _ (le_of_eq rfl)

theorem irkN_ts_cost (hP : N.sz < 2 ^ Z) (k : ℕ) (hk : k < N.pl.nTs) :
    ((irkN N).ts k).cost ≤ (4 * Z + 97) * cB Z + cB Z :=
  irkN_bind_cost hP _ (tsWR_cost_le rfl hP k hk)

theorem irkN_roV_cost (hP : N.sz < 2 ^ Z) (x : ℕ) (hx : x < 2 ^ Z) :
    ((irkN N).roV x).cost ≤ (4 * Z + 97) * cB Z + 3 * cB Z :=
  irkN_bind_cost hP _ (roVR_cost_le rfl hP x hx)

/-- The placement of the colour wires of a time slot: the offsets of the invocation, the offsets
of the colour wires (`26` operations) and the placement (`chPlR_cost_le`). -/
theorem irkN_chPl_cost (hP : N.sz < 2 ^ Z) (hH : N.pl.nb * 2 ^ N.pl.hc ≤ N.pl.H) (i x : ℕ)
    (hi : i < 2 ^ N.pl.hc) (hx : x < 2 ^ Z) :
    ((irkN N).chPl i x).cost ≤ (4 * Z + 97) * cB Z + (26 * cB Z + 19 * cB Z) := by
  have p4 := Nat.two_pow_pos N.pl.hc
  have hnb : N.pl.nb ≤ N.pl.H := le_trans (Nat.le_mul_of_pos_right _ p4) hH
  have hQ := cwN_sz_le N hnb
  refine irkN_bind_cost hP (fun O => do
    let O' ← Level.CWg.offC (N.cwN O.nRoV)
    chPlR O O' i x) ?_
  rw [cost_bind, Level.CWg.offC_val]
  exact Nat.add_le_add (Level.CWg.offC_cost_le _ (lt_of_le_of_lt hQ hP))
    (chPlR_cost_le rfl rfl hP hH i x hi hx)

end Fields

/-! ### The per-call costs of the rank functions of an invocation -/

section Inst

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- The supply's registers have at most as many ranks as the invocation has wires. -/
lemma card_Reg_le : Rk.card (Reg (Lr + Lc + Li + (P.sp h).M) (P.sp h).q (Hn l h) (P.wid h)) ≤
    (IWO.ofN (IWN.of P h Lr Lc Li Scc)).card := by
  have e0 : Rk.card (Reg (Lr + Lc + Li + (P.sp h).M) (P.sp h).q (Hn l h) (P.wid h)) =
      Lr + Lc + Li + (P.sp h).M + Rk.card (RegR (P.sp h).q (Hn l h) (P.wid h)) := rfl
  have e1 := pks_eq P h Lr Lc Li Scc
  have e2 := anS_pks P h Lr Lc Li Scc
  have c1 := (le_thr (IWN.of P h Lr Lc Li Scc)).1
  have e3 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nLabSupR = Lr + (Lc + Li) +
      ((IWO.ofN (IWN.of P h Lr Lc Li Scc)).anS - (IWO.ofN (IWN.of P h Lr Lc Li Scc)).sup) +
      ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) := rfl
  omega

/-- The bank's scratch has `2 nEw + nB` wires. -/
lemma card_PkS : Rk.card (PkS (P.sp h).q (Hn l h) (P.wid h) (P.sp h).Rb
    (BatchW.ancN (P.sp h).rt.k (P.sp h).Rb)) = (IWN.of P h Lr Lc Li Scc).pl.nEw +
      ((IWN.of P h Lr Lc Li Scc).pl.nEw + (IWN.of P h Lr Lc Li Scc).pl.nB) := by
  have e2 := anS_pks P h Lr Lc Li Scc
  have e3 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).anS = (IWO.ofN (IWN.of P h Lr Lc Li Scc)).pks +
      ((IWN.of P h Lr Lc Li Scc).pl.nEw + (IWN.of P h Lr Lc Li Scc).pl.nEw) +
      (IWN.of P h Lr Lc Li Scc).pl.nB := rfl
  omega

/-- The node's wires `NW4` are the persistent wires `nCX`. -/
lemma card_NW4 : Rk.card (NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) =
    (IWN.of P h Lr Lc Li Scc).pl.nCX := by
  have e := nWg_eq (l := l) h
  have e' : Rk.card (WN (hcL l h) (jcL l h) (CWt l h)) = nWg (hcL l h) (jcL l h) (CWt l h) :=
    Rk.card_eq_fintypeCard
  show 4 + (1 + ((hcL l h + 1) + (Rk.card (WN (hcL l h) (jcL l h) (CWt l h)) +
    (1 + ((hcL l h + jcL l h) + Rk.card (CDt l h)))))) =
    4 + (1 + ((hcL l h + 1) + (3 + ((hcL l h + jcL l h) + Rk.card (CWt l h)) + 1))) +
      ((hcL l h + jcL l h) + Rk.card (CDt l h))
  omega

/-- **Per-call cost bounds of the counted rank functions of an invocation** (`InvG.IRk.Cost`):
every evaluation on the rank of an argument costs at most `(4 Z + 142) cB Z` when the numbers of
the invocation lie below `2 ^ Z` (`IWN.sz`). -/
theorem irkN_cost [Fintype Scc] [DecidableEq Scc] (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l) {Z : ℕ}
    (N : IWN) (hN : N = IWN.of P h Lr Lc Li Scc) (hP : N.sz < 2 ^ Z) :
    (irkN N).Cost P h Lr Lc Li Scc ((4 * Z + 142) * cB Z) := by
  subst hN
  have hle : ∀ c, c ≤ 45 * cB Z → (4 * Z + 97) * cB Z + c ≤ (4 * Z + 142) * cB Z := by
    intro c hc
    have : (4 * Z + 142) * cB Z = (4 * Z + 97) * cB Z + 45 * cB Z := by ring
    omega
  have hc := card_le_sz (IWN.of P h Lr Lc Li Scc)
  have hb : Lr + (Lc + (Li + (P.gI h + P.kI h))) + (2 ^ Lr + 2 ^ Lc) +
      2 ^ Lr * 2 ^ (Li + (P.gI h + P.kI h) + 1) + 2 ^ Lc * (P.wid h + P.wid h + 1) +
      (P.wid h + P.wid h + 1) + 1 < 2 ^ Z := bndTb hP
  have p0 := Nat.two_pow_pos Lr
  have p1 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos (Li + (P.gI h + P.kI h))
  have eL : Lch P h Li = Li + (P.gI h + P.kI h) + 1 := rfl
  have hreg := card_Reg_le P h Lr Lc Li Scc
  have hpks := card_PkS P h Lr Lc Li Scc
  have hnw4 := card_NW4 P h Lr Lc Li Scc
  have hts : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) =
      2 + (1 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) := nWg_eq (l := l) h
  have hH : (IWN.of P h Lr Lc Li Scc).pl.nb * 2 ^ (IWN.of P h Lr Lc Li Scc).pl.hc ≤
      (IWN.of P h Lr Lc Li Scc).pl.H := le_of_eq rfl
  have hnb : (IWN.of P h Lr Lc Li Scc).pl.nb ≤ (IWN.of P h Lr Lc Li Scc).pl.H :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hH
  have hcw := cwN_sz_le (IWN.of P h Lr Lc Li Scc) hnb
  rw [cwN_of] at hcw
  have hcwc := Graded.Gen.InvG.card_CWg (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h))
  have hcws : (CWgN.of (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h)
      (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h))).card ≤ (CWgN.of (RoV Lr Lc (Li + P.Lin (h + 1))
      (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23
      (2 * hcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))).sz := by
    simp only [CWgN.sz]; omega
  exact {
    md := fun i => (irkN_md_cost hP i i.isLt).trans (hle _ (by omega))
    en := (irkN_en_cost hP).trans (hle _ (by omega))
    yi := fun i => (irkN_yi_cost hP i (by have := i.isLt; omega)).trans (hle _ (by omega))
    iR := fun a => (irkN_iR_cost hP _ (Rk.rk a).isLt).trans (hle _ (by omega))
    e := fun b => (irkN_e_cost hP _ (Rk.rk b).isLt).trans (hle _ (by omega))
    g := fun p => (irkN_g_cost hP _ (Rk.rk p).isLt).trans (hle _ (by omega))
    reg := fun v => (irkN_reg_cost hP _ (by have := (Rk.rk v).isLt; omega)).trans
      (hle _ (by omega))
    pks := fun v => (irkN_pks_cost hP _ (by have := (Rk.rk v).isLt; omega)).trans
      (hle _ (by omega))
    r := fun i => (irkN_r_cost hP i i.isLt).trans (hle _ (by omega))
    gB := fun i => (irkN_gB_cost hP i i.isLt).trans (hle _ (by omega))
    eB := fun i => (irkN_eB_cost hP i i.isLt).trans (hle _ (by omega))
    iG := fun p => (irkN_iG_cost hP _ (Rk.rk p).isLt).trans (hle _ (by omega))
    iC := fun x => (irkN_iC_cost hP _ (Rk.rk x).isLt).trans (hle _ (by omega))
    wd := fun ck => (irkN_wd_cost hP _ (Rk.rk ck).isLt).trans (hle _ (by omega))
    ax := (irkN_ax_cost hP).trans (hle _ (by omega))
    tg := fun k => (irkN_tg_cost hP k (Nat.lt_succ_of_lt k.isLt)).trans (hle _ (by omega))
    tg0 := (irkN_tg0_cost hP).trans (hle _ (by omega))
    q4 := fun v => (irkN_q4_cost hP _ (by have := (Rk.rk v).isLt; omega)).trans
      (hle _ (by omega))
    anS := fun i => (irkN_anS_cost hP i i.isLt).trans (hle _ (by omega))
    anG := fun i => (irkN_anG_cost hP i i.isLt).trans (hle _ (by omega))
    wmu := fun i => (irkN_wmu_cost hP i i.isLt).trans (hle _ (by omega))
    wsd := fun k => (irkN_wsd_cost hP k k.isLt).trans (hle _ (by omega))
    wsc := fun x => (irkN_wsc_cost hP _ (Rk.rk x).isLt).trans (hle _ (by omega))
    dat := fun v => (irkN_dat_cost hP _ (by
        have := (Rk.rk (eWI hl h hh v)).isLt
        rw [rk_eWI h hl hh v] at this
        exact this)).trans (hle _ (by omega))
    swd := fun ck => (irkN_swd_cost hP _ (Rk.rk ck).isLt).trans (hle _ (by omega))
    sax := (irkN_sax_cost hP).trans (hle _ (by omega))
    ts := fun k => (irkN_ts_cost hP k (by
        have := k.isLt
        show (k : ℕ) < hcL l h + (3 + ((hcL l h + jcL l h) + Rk.card (CWt l h))) + 2
        omega)).trans (hle _ (by omega))
    chPl := fun i v => (irkN_chPl_cost hP hH i _ i.isLt (by
        have := (Rk.rk v).isLt
        have e : Rk.card (CWs P h Lr Lc Li Scc) = _ := hcwc
        omega)).trans (hle _ (by omega)) }

/-- The child calls' read-only region has one wire more than the read-only region of the colour
circuits (the direction). -/
lemma card_RoC : Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) =
    (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nRoV + 1 := by
  rw [← card_RoV P h Lr Lc Li Scc]
  show Lr + (Lc + (Li + P.Lin (h + 1) + 1)) + _ = Lr + (Lc + (Li + P.Lin (h + 1))) + _ + 1
  omega

/-- **The embedding of the child call's read-only region** (`(irkN N).roV`): per-call cost and
values below the read-only region of the colour circuits and its two mode wires (the hypotheses
of `Level.CWg.callGR_cost_le`). -/
theorem irkN_roV_bound {Z : ℕ} (N : IWN) (hN : N = IWN.of P h Lr Lc Li Scc) (hP : N.sz < 2 ^ Z)
    (x : ℕ) (hx : x < Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h))) :
    ((irkN N).roV x).cost ≤ (4 * Z + 97) * cB Z + 3 * cB Z ∧
      ((irkN N).roV x).val <
        Rk.card (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) + 2 := by
  subst hN
  have e1 := card_RoC P h Lr Lc Li Scc
  have e2 := card_RoV P h Lr Lc Li Scc
  have h1 := nLabV_le_nRoV (IWN.of P h Lr Lc Li Scc)
  have h2 := (le_thr (IWN.of P h Lr Lc Li Scc)).2
  have h3 := card_le_sz (IWN.of P h Lr Lc Li Scc)
  have e3 := card_sum (IWN.of P h Lr Lc Li Scc)
  have e4 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).nRoV = Lr + (Lc + (Li + (P.gI h + P.kI h))) +
      (2 ^ Lr + 2 ^ Lc) + 2 ^ Lr * 2 ^ (Li + (P.gI h + P.kI h) + 1) +
      2 ^ Lc * (P.wid h + P.wid h + 1) + (P.wid h + P.wid h + 1) + 1 := rfl
  have p0 := Nat.two_pow_pos Lr
  have p1 := Nat.two_pow_pos Lc
  have p3 := Nat.two_pow_pos (Li + (P.gI h + P.kI h))
  refine ⟨irkN_roV_cost hP x (by omega), ?_⟩
  simp only [irkN, val_bind, offC_val, roVR, ltC_val, eqN_val, Level.CWg.val_ite, val_pure,
    subC_val, decide_eq_true_eq]
  split_ifs <;> omega

/-- **The placement of the wires of a child call** (`callGR` with the embedding `(irkN N).roV`
and the compact addresses `D.eIn`, then `(irkN N).chPl i`): its per-call cost on the ranks of the
child call's wires (the hypothesis `hcr` of `InvG.invR_cost_le`). -/
theorem irkN_hcr [Fintype Scc] [DecidableEq Scc] (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l)
    (hT : h ≤ P.top) {Z : ℕ} (N : IWN) (hN : N = IWN.of P h Lr Lc Li Scc) (hP : N.sz < 2 ^ Z)
    {D : InvG.IPl} (hD : D.OK P h hT) {cad : ℕ} (had : ∀ i, i < P.Lin h → (D.eIn i).cost ≤ cad)
    (hW : Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) < 2 ^ Z) (i : Fin (2 ^ hcL l h)) (d : Fin 3)
    (x : ℕ) (hx : x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) :
    (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
        (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0 (irkN N).roV
        D.eIn d x).cost +
      ((irkN N).chPl i (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
        (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0 (irkN N).roV
        D.eIn d x).val).cost ≤
      16 * cB Z + ((4 * Z + 97) * cB Z + 3 * cB Z) + cad +
        ((4 * Z + 97) * cB Z + (26 * cB Z + 19 * cB Z)) := by
  have hR := irkN_OK P h Lr Lc Li Scc hl hh N hN
  subst hN
  have hH : (IWN.of P h Lr Lc Li Scc).pl.nb * 2 ^ (IWN.of P h Lr Lc Li Scc).pl.hc ≤
      (IWN.of P h Lr Lc Li Scc).pl.H := le_of_eq rfl
  have hnb : (IWN.of P h Lr Lc Li Scc).pl.nb ≤ (IWN.of P h Lr Lc Li Scc).pl.H :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hH
  have hcw := cwN_sz_le (IWN.of P h Lr Lc Li Scc) hnb
  rw [cwN_of] at hcw
  have hQ : (InvG.ISz.of P h Lr Lc Li Scc).cw.sz < 2 ^ Z := lt_of_le_of_lt hcw hP
  have hcard : Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) =
      Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) + (P.Lin h + (2 + (Rk.card (CWt l h) +
        Rk.card (CDt l h) + (nbOf h * (P.wid h + P.wid h) + Rk.card Scc)))) := by
    show Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) + P.Lin h + (2 + ((Rk.card (CWt l h) +
      Rk.card (CDt l h)) + (nbOf h * (P.wid h + P.wid h) + Rk.card Scc))) = _
    omega
  -- the cost of the placement of the call
  have c1 := Gen.Level.CWg.callGR_cost_le (O := CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw) rfl
    hQ (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
    (irkN (IWN.of P h Lr Lc Li Scc)).roV D.eIn d x (cro := (4 * Z + 97) * cB Z + 3 * cB Z)
    (cad := cad) d.isLt (by show x < _; rw [hcard] at hx; exact hx)
    (by show _ < 2 ^ Z; rw [hcard] at hW; exact hW)
    (fun j hj => irkN_roV_bound P h Lr Lc Li Scc _ rfl hP j hj)
    (fun j hj => ⟨had j hj, by
      have e := hD.eIn ⟨j, hj⟩
      have := (Rk.rk ((P.eIn h hT) ⟨j, hj⟩)).isLt
      show (D.eIn j).val < hcL l h + jcL l h + jcL l h
      rw [e]
      exact this⟩)
  -- the value of the placement: a rank of a colour wire
  have e : ((Rk.rk (Rk.unrk (⟨x, hx⟩ : Fin (Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)))) :
      Fin _) : ℕ) = x := by rw [Rk.rk_unrk]
  have ev := Gen.Level.CWg.callGR_val (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hT).toEmbedding (irkN (IWN.of P h Lr Lc Li Scc)).roV D.eIn hR.roV hD.eIn d
    (Rk.unrk ⟨x, hx⟩)
  rw [e] at ev
  have hv : (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
      (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
      (irkN (IWN.of P h Lr Lc Li Scc)).roV D.eIn d x).val < 2 ^ Z := by
    have hc := Graded.Gen.InvG.card_CWg (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
      (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
      (nWg (hcL l h) (jcL l h) (CWt l h))
    have hs : (InvG.ISz.of P h Lr Lc Li Scc).cw.card ≤ (InvG.ISz.of P h Lr Lc Li Scc).cw.sz := by
      simp only [CWgN.sz]; omega
    erw [ev]
    have := (Rk.rk (Graded.Level.CWg.callG (n1 := 23) (n2 := 2 * hcL l h)
      (n3 := nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
      (P.eIn h hT).toEmbedding d (Rk.unrk ⟨x, hx⟩))).isLt
    have hcs : (InvG.ISz.of P h Lr Lc Li Scc).cw.card = Rk.card (Graded.Level.CWg
        (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h) (CWt l h)
        (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))) :=
      hc.symm
    omega
  have c2 := irkN_chPl_cost hP hH i _ i.isLt hv
  omega

/-- **The numbering of the wires of a child call through time slot `i`**: the placement of call
`d` on ranks (`callGR` with the embedding `roVR` and compact addresses `adR` computing `P.eIn`),
then the placement of the colour circuit (`chPlR`), then a counted numbering `fR` of the
invocation's wires compute `f ∘ chPl i ∘ callG (roV …) (P.eIn h hT) d` on the ranks of the
child call's wires. -/
theorem chCallR_val [Fintype Scc] [DecidableEq Scc] (hT : h ≤ P.top) (adR : ℕ → Cnt ℕ)
    (had : ∀ i : Fin (P.Lin h), (adR i).val = ((Rk.rk ((P.eIn h hT) i) : Fin _) : ℕ))
    (f : IW P h Lr Lc Li Scc → ℕ) (fR : ℕ → Cnt ℕ) (hf : ∀ w, (fR (Rk.rk w)).val = f w)
    (i : Fin (2 ^ hcL l h)) (d : Fin 3) (x : P.CW h Lr Lc (Lch P h Li) Scc) :
    (do
      let y ← Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
        (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
        (roVR (IWO.ofN (IWN.of P h Lr Lc Li Scc))) adR d (Rk.rk x)
      let z ← chPlR (IWO.ofN (IWN.of P h Lr Lc Li Scc))
        (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw) i y
      fR z).val =
      f (chPl P h Lr Lc Li Scc i (Graded.Level.CWg.callG (n1 := 23) (n2 := 2 * hcL l h)
        (n3 := nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
        (P.eIn h hT).toEmbedding d x)) := by
  have ev := Gen.Level.CWg.callGR_val (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
    (hcL l h) (jcL l h) (CWt l h) (CDt l h) Scc (nbOf h) (P.wid h) 23 (2 * hcL l h)
    (nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hT).toEmbedding (roVR (IWO.ofN (IWN.of P h Lr Lc Li Scc))) adR
    (roVR_val P h Lr Lc Li Scc) had d x
  simp only [val_bind]
  erw [ev, chPlR_val P h Lr Lc Li Scc i, hf]

end Inst

end IL

end Gen

end Graded
