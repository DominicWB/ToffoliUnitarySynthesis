import GradedSynthesis.Gen.InvLayCost
import GradedSynthesis.Gen.InvPre

/-!
# The placements of the child calls with the counted sizes (Theorem 2.2)

The rank families of an invocation are evaluated with the sizes of the invocation computed by a
counted computation `c : Cnt IWN` (`InvG.IRk.pre c irkN`: every evaluation runs `c` first). The
placement of the wires of a child call (`callGR` with the embedding of the read-only region,
then the placement of the colour circuit of the time slot) evaluates `c` twice:

* **`irkN_hcr_pre`**: its cost on the ranks of the child call's wires is the bound of
  `irkN_hcr` plus `2 c.cost` (the hypothesis `hcr` of `InvG.invR_cost_le` for
  `InvG.IRk.pre c irkN`);
* `card_IW`: the number of wires of the invocation is the offset `card` of its sizes (so
  `IWN.sz N < 2 ^ Z` bounds the ranks of its wires).
-/

set_option synthInstance.maxSize 65536

namespace Graded

namespace Gen

namespace IL

open Exec Graded.Level Graded.Round Graded.Prog Graded.Supply Graded.Bank

section Pre

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- **The placement of the wires of a child call with the counted sizes** `c`: the bound of
`irkN_hcr` plus one evaluation of `c` for the embedding of the read-only region and one for the
placement of the colour circuit. -/
theorem irkN_hcr_pre [Fintype Scc] [DecidableEq Scc] (hl : 4095 ≤ l) (hh : h ≤ Depth.kk l)
    (hT : h ≤ P.top) {Z : ℕ} (c : Cnt IWN) (hc : c.val = IWN.of P h Lr Lc Li Scc)
    (hP : c.val.sz < 2 ^ Z) {D : InvG.IPl} (hD : D.OK P h hT) {cad : ℕ}
    (had : ∀ i, i < P.Lin h → (D.eIn i).cost ≤ cad)
    (hW : Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) < 2 ^ Z) (i : Fin (2 ^ hcL l h)) (d : Fin 3)
    (x : ℕ) (hx : x < Rk.card (P.CW h Lr Lc (Lch P h Li) Scc)) :
    (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
        (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
        (InvG.IRk.pre c irkN).roV D.eIn d x).cost +
      ((InvG.IRk.pre c irkN).chPl i (Gen.Level.CWg.callGR
        (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw) (InvG.ISz.of P h Lr Lc Li Scc).nRc
        (InvG.ISz.of P h Lr Lc Li Scc).Lin0 (InvG.IRk.pre c irkN).roV D.eIn d x).val).cost ≤
      16 * cB Z + ((4 * Z + 97) * cB Z + 3 * cB Z) + cad +
        ((4 * Z + 97) * cB Z + (26 * cB Z + 19 * cB Z)) + 2 * c.cost := by
  have hR := InvG.IRk.pre_ok P hl h hh Lr Lc Li Scc c irkN
    (irkN_OK P h Lr Lc Li Scc hl hh c.val hc)
  have eroV : ∀ j, ((InvG.IRk.pre c irkN).roV j).cost = c.cost + ((irkN c.val).roV j).cost ∧
      ((InvG.IRk.pre c irkN).roV j).val = ((irkN c.val).roV j).val := fun j =>
    ⟨by simp only [InvG.IRk.pre, cost_bind], by simp only [InvG.IRk.pre, val_bind]⟩
  have echPl : ∀ j y, ((InvG.IRk.pre c irkN).chPl j y).cost =
      c.cost + ((irkN c.val).chPl j y).cost := fun j y => by
    simp only [InvG.IRk.pre, cost_bind]
  have hH : c.val.pl.nb * 2 ^ c.val.pl.hc ≤ c.val.pl.H := by rw [hc]; exact le_of_eq rfl
  have hnb : c.val.pl.nb ≤ c.val.pl.H :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hH
  have hcw := cwN_sz_le c.val hnb
  have hP' := hP
  rw [hc, cwN_of] at hcw
  rw [hc] at hP'
  have hQ : (InvG.ISz.of P h Lr Lc Li Scc).cw.sz < 2 ^ Z := lt_of_le_of_lt hcw hP'
  have hcard : Rk.card (P.CW h Lr Lc (Lch P h Li) Scc) =
      Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) + (P.Lin h + (2 + (Rk.card (CWt l h) +
        Rk.card (CDt l h) + (nbOf h * (P.wid h + P.wid h) + Rk.card Scc)))) := by
    show Rk.card (RoC Lr Lc (Lch P h Li) (P.kr h)) + P.Lin h + (2 + ((Rk.card (CWt l h) +
      Rk.card (CDt l h)) + (nbOf h * (P.wid h + P.wid h) + Rk.card Scc))) = _
    omega
  -- the cost of the placement of the call
  have c1 := Gen.Level.CWg.callGR_cost_le (O := CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw) rfl
    hQ (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
    (InvG.IRk.pre c irkN).roV D.eIn d x (cro := c.cost + ((4 * Z + 97) * cB Z + 3 * cB Z))
    (cad := cad) d.isLt (by show x < _; rw [hcard] at hx; exact hx)
    (by show _ < 2 ^ Z; rw [hcard] at hW; exact hW)
    (fun j hj => by
      have b := irkN_roV_bound P h Lr Lc Li Scc c.val hc hP j hj
      rw [(eroV j).1, (eroV j).2]
      exact ⟨Nat.add_le_add_left b.1 _, b.2⟩)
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
    (P.eIn h hT).toEmbedding (InvG.IRk.pre c irkN).roV D.eIn hR.roV hD.eIn d
    (Rk.unrk ⟨x, hx⟩)
  rw [e] at ev
  have hv : (Gen.Level.CWg.callGR (CWgO.ofN (InvG.ISz.of P h Lr Lc Li Scc).cw)
      (InvG.ISz.of P h Lr Lc Li Scc).nRc (InvG.ISz.of P h Lr Lc Li Scc).Lin0
      (InvG.IRk.pre c irkN).roV D.eIn d x).val < 2 ^ Z := by
    have hcc := Graded.Gen.InvG.card_CWg (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))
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
      hcc.symm
    omega
  have c2 := irkN_chPl_cost hP hH i _ (by rw [hc]; exact i.isLt) hv
  rw [echPl]
  omega

/-- **The number of wires of an invocation** is the offset `card` of the sizes of the
invocation. -/
theorem card_IW : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).card = Rk.card (IW P h Lr Lc Li Scc) := by
  have e1 : Rk.card (IW P h Lr Lc Li Scc) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).sc + Rk.card (ScN P h Lr Lc Li Scc) := by
    show Rk.card (RoC Lr Lc Li (P.kr (h + 1))) + P.Lin (h + 1) + (2 + (Rk.card (CXh l (h + 1)) +
      (1 * (P.wid (h + 1) + P.wid (h + 1)) + Rk.card (ScN P h Lr Lc Li Scc)))) = _
    rw [sc_eq, res_eq, per_eq, md_eq, li_eq]
    omega
  have e2 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).sc + Rk.card (ScN P h Lr Lc Li Scc) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).cwd + Rk.card (ScR P h Lc Scc) := by
    show (IWO.ofN (IWN.of P h Lr Lc Li Scc)).sc + (1 + (2 ^ Lch P h Li +
      (2 ^ Lr * 2 ^ Lch P h Li + Rk.card (ScR P h Lc Scc)))) = _
    rw [cwd_eq]
    omega
  have e3 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).cwd + Rk.card (ScR P h Lc Scc) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).wmu + Rk.card (ScW P h Scc) := by
    show (IWO.ofN (IWN.of P h Lr Lc Li Scc)).cwd + ((2 ^ Lc * P.kr h + (P.kr h + 1)) +
      ((2 ^ Lc * rS l h + 1) + Rk.card (ScW P h Scc))) = _
    rw [wmu_eq, swd_eq]
    omega
  have e4 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).wmu + Rk.card (ScW P h Scc) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).anS + Rk.card (ScL l h Scc) := by
    show (IWO.ofN (IWN.of P h Lr Lc Li Scc)).wmu + ((2 + (rS l h + Rk.card (SwT l h))) +
      (Rk.card (SupS P h) + Rk.card (ScL l h Scc))) = _
    rw [anS_eq, sup_eq]
    omega
  have e5 : (IWO.ofN (IWN.of P h Lr Lc Li Scc)).anS + Rk.card (ScL l h Scc) =
      (IWO.ofN (IWN.of P h Lr Lc Li Scc)).card := by
    show (IWO.ofN (IWN.of P h Lr Lc Li Scc)).anS + ((5 + 2) + (Rk.card (TsA l h) +
      (Rk.card (PieceR l h) + Rk.card Scc))) = _
    rw [cardI_eq, ch_eq, pc_eq, ts_eq]
    omega
  omega

end Pre

end IL

end Gen

end Graded
