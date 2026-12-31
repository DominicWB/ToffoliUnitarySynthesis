import GradedSynthesis.Gen.InvShape

/-!
# The size of the description of an invocation (Theorem 2.2)

The description `invR` of an invocation (Gen/InvMain.lean) consists of gate blocks of the lengths
of the gate lists of the invocation, one consumption node (two registers of `2 Rb w` wires and its
correction rule) and the descriptions of the `3 · 2^{hc}` child calls. For every numbering with
values below `2^Z` its size is at most an explicit polynomial `sizeI S Z` in the numbers `S` of
the invocation and `Z`, plus the sizes of the child descriptions (`invR_sizeLE`, in the form
`CallRec.SizeLE` of the recursion).

* lengths of the generated gate lists: `length_decoderR'`, `length_hYR`, `length_gPrepR`,
  `length_decR`, `length_preR_le`, `length_preCR_le`, `length_postCR_le`, …;
* `ruleSz`, `size_ruleR_le`: the size of the correction rule of the consumption (its nominal
  table size, its operand size, the table, and the bit lengths of its wires);
* `supSz`, `size_supR_le`: the supply stage; `wordSz`, `size_wordR_le`: the basis words;
  `slotSz`, `size_slotG_le`: a time slot without its child descriptions;
* **`sizeI`**, **`invR_sizeLE`**, `invR_sizeLE_I`: the invocation.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level Graded.Round Graded.Depth Graded.Prog Graded.Supply Graded.Bank

/-! ### Lengths of the generated gate lists -/

lemma length_decoderR' (k : ℕ) (xR eR : ℕ → Cnt ℕ) :
    (decoderR k xR eR).val.length = 2 ^ (k + 1) - 1 := by
  rw [decoderR_val id k (fun i : Fin k => (xR i).val)
    (fun a => (eR (Rk.rk a : Fin (Rk.card (Bits (Fin k))))).val) _ _ (fun i => rfl)
    (fun a => rfl), List.length_map, length_decoder]

lemma length_hYR (L q H w : ℕ) (eR : ℕ → Cnt ℕ) :
    (Supply.hYR L q H w eR).val.length = H * 3 * (w + w) := by
  let W : Graded.Supply.Wires (Fin (Rk.card (Reg L q H w))) L q H w :=
    ⟨fun v => Rk.rk v, Rk.rk_injective⟩
  rw [Supply.hYR_val W (fun i => (eR i).val) eR (fun _ => rfl), List.length_map, W.length_hY]

lemma length_gPrepR (Lr Li : ℕ) (yiR RR eR gR : ℕ → Cnt ℕ) :
    (Ext.gPrepR Lr Li yiR RR eR gR).val.length = (2 ^ (Li + 1) - 1) + 2 ^ Lr * 2 ^ Li := by
  simp only [Ext.gPrepR, val_bind, appendC_val, List.length_append, length_decoderR',
    Ext.length_gLayerR]

lemma length_decR (g k : ℕ) (gBR eBR indR pIR encGR encR : ℕ → Cnt ℕ) :
    (Gen.Level.USup.ULay.decR g k gBR eBR indR pIR encGR encR).val.length =
      (2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1) := by
  simp only [Gen.Level.USup.ULay.decR, val_bind, appendC_val, List.length_append,
    length_decoderR']

lemma length_preR_le (M R h q k : ℕ) (τR : ℕ → Cnt (ℕ × ℕ × ℕ)) (wR : ℕ → Cnt ℕ)
    (mR : ℕ → ℕ → Cnt (ℕ × ℕ)) (nbrR pAR pBR tAR tBR bLR bRR : ℕ → ℕ → Cnt ℕ)
    (indR ancR : ℕ → Cnt ℕ) :
    (Gen.Bank.preR M R h q k τR wR mR nbrR pAR pBR tAR tBR bLR bRR indR ancR).val.length ≤
      2 * (h * q) + BatchW.ancN k R * M + 2 * (q * (2 * h + 6 * (k * 2 ^ k) + 3 * R)) := by
  have := Gen.Bank.length_loadsR_le M R h q k τR wR mR nbrR pAR pBR tAR tBR indR ancR
  simp only [Gen.Bank.preR, val_bind, pow2C_val, mulC_val, addN_val, appendC_val,
    List.length_append, Gen.Bank.length_routeR]
  omega

lemma length_grPre (wa we g : ℕ) (an : Fin 2 → ℕ) : (Colour.grPre wa we g an).length = 10 := by
  simp [Colour.grPre, Colour.grPh]

lemma length_grPost (wa we g : ℕ) (an : Fin 2 → ℕ) : (Colour.grPost wa we g an).length = 10 := by
  simp [Colour.grPost, Colour.grPh]

lemma length_sfG (s : Fin 4 → ℕ) (we fl : ℕ) (an : Fin 5 → ℕ) :
    (Colour.sfG s we fl an).length = 14 := by
  simp [Colour.sfG, Colour.sfPre, Colour.sfMid]

/-! ### The correction rule -/

/-- The data length of a list of wires below `2^Z`. -/
lemma wlen_le {Z : ℕ} (l : List ℕ) (hl : ∀ v ∈ l, v < 2 ^ Z) :
    CRule.wlen l ≤ l.length * (Z + 1) := by
  unfold CRule.wlen
  have := List.sum_le_card_nsmul (l.map fun w => Nat.size w + 1) (Z + 1) (fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have := Nat.size_le.2 (hl w hw)
    omega)
  simpa using this

/-- The number of entries of a table in the layout of `CRule.ofAbs`. -/
lemma sum_qTab {Lr Lc Li m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ((qTab Q).map fun q => (q.map fun q => (q.map fun q =>
      (q.map List.length).sum).sum).sum).sum = 2 ^ Lr * (2 ^ Lc * (2 ^ Li * (m * m))) := by
  simp only [qTab, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.length_ofFn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rfl

/-- **The size bound of the correction rule** of a consumption with labels `Lr`, `Lc`, `Li`,
`m` measured bits and wires below `2^Z`. -/
def ruleSz (Lr Lc Li m Z : ℕ) : ℕ :=
  2 ^ Lr * 2 ^ Li * (2 ^ Lc * (m + 1)) * (m + 1) + (Lr + Lc + Li + 2 * m + 4) +
    2 ^ Lr * (2 ^ Lc * (2 ^ Li * (m * m))) +
    (2 ^ Lr * 2 ^ Li + 2 ^ Lc + 2 ^ Lc * (m + 1) + m + m) * (Z + 1) + Z + Z

lemma forC_val_lt {Z m : ℕ} (xN : ℕ → Cnt ℕ) (hx : ∀ r, (xN r).val < 2 ^ Z) :
    ∀ v ∈ (forC m xN).val, v < 2 ^ Z := by
  intro v hv
  rw [forC_val] at hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  exact hx i

/-- **The size of the counted correction rule.** -/
theorem size_ruleR_le {Z : ℕ} (Lr Lc Li m : ℕ)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (QtR : Cnt (List (List (List (List (List Bool)))))) (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ)
    (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (oN : ℕ → Cnt ℕ) (hQ : QtR.val = qTab Q)
    (hg : ∀ r, (gN r).val < 2 ^ Z) (hC : ∀ r, (CN r).val < 2 ^ Z) (hwd : ∀ r, (wdN r).val < 2 ^ Z)
    (haux : auxN.val < 2 ^ Z) (htg : ∀ r, (tgN r).val < 2 ^ Z) (ht0 : t0N.val < 2 ^ Z)
    (ho : ∀ r, (oN r).val < 2 ^ Z) :
    CRule.size (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN).val ≤ ruleSz Lr Lc Li m Z := by
  have w1 := wlen_le _ (forC_val_lt (m := 2 ^ Lr * 2 ^ Li) gN hg)
  have w2 := wlen_le _ (forC_val_lt (m := 2 ^ Lc) CN hC)
  have w3 := wlen_le _ (forC_val_lt (m := 2 ^ Lc * (m + 1)) wdN hwd)
  have w4 := wlen_le _ (forC_val_lt (m := m) tgN htg)
  have w5 := wlen_le _ (forC_val_lt (m := m) oN ho)
  have a1 := Nat.size_le.2 haux
  have a2 := Nat.size_le.2 ht0
  simp only [length_forC] at w1 w2 w3 w4 w5
  simp only [ruleR, val_bind, val_pure, pow2C_val, mulC_val, addN_val, CRule.size, CRule.tN,
    CRule.zR, hQ, sum_qTab, ruleSz]
  have e : (2 ^ Lr * 2 ^ Li + 2 ^ Lc + 2 ^ Lc * (m + 1) + m + m) * (Z + 1) =
      2 ^ Lr * 2 ^ Li * (Z + 1) + 2 ^ Lc * (Z + 1) + 2 ^ Lc * (m + 1) * (Z + 1) + m * (Z + 1) +
        m * (Z + 1) := by ring
  rw [e]
  omega

/-! ### The supply stage -/

@[simp] lemma size_feed (r o : List ℕ) (x : CRule) :
    Prg.size CRule.sem (.feed r o x) = r.length + o.length + CRule.size x + 1 := rfl

lemma bkR_val_lt {Lx M q H w B : ℕ} {eR fR : ℕ → Cnt ℕ} (he : ∀ r, (eR r).val < B)
    (hf : ∀ r, (fR r).val < B) (r : ℕ) : (Level.USup.bkR Lx M q H w eR fR r).val < B := by
  simp only [Level.USup.bkR, val_bind]
  split
  · exact he _
  · simp only [val_bind]
    exact hf _

lemma bankRegR_val_lt {Rb w B : ℕ} (P : BankPl) (hL : ∀ j i, (P.bL j i).val < B)
    (hR : ∀ j i, (P.bR j i).val < B) (i : ℕ) : (bankRegR Rb w P i).val < B := by
  simp only [bankRegR, val_bind]
  split
  · simp only [Gen.Bank.bankLR, val_bind]
    exact hL _ _
  · simp only [val_bind, Gen.Bank.bankRR]
    exact hR _ _

lemma bankRegR_bankPl_lt {Rb w B oB oI oA oT oL oR oN w' : ℕ} {bk : ℕ → Cnt ℕ}
    (hb : ∀ r, (bk r).val < B) (i : ℕ) :
    (bankRegR Rb w (bankPl oB oI oA oT oL oR oN w' bk) i).val < B :=
  bankRegR_val_lt _ (fun _ _ => by simp only [bankPl, val_bind]; exact hb _)
    (fun _ _ => by simp only [bankPl, val_bind]; exact hb _) i

/-- The size of the counted consumption node with its correction rule. -/
lemma size_feedR_le {Z Lr Lc Li m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (rN oN : ℕ → Cnt ℕ) (QtR : Cnt (List (List (List (List (List Bool))))))
    (gN CN wdN : ℕ → Cnt ℕ) (auxN : Cnt ℕ) (tgN : ℕ → Cnt ℕ) (t0N : Cnt ℕ) (hQ : QtR.val = qTab Q)
    (hg : ∀ r, (gN r).val < 2 ^ Z) (hC : ∀ r, (CN r).val < 2 ^ Z) (hwd : ∀ r, (wdN r).val < 2 ^ Z)
    (haux : auxN.val < 2 ^ Z) (htg : ∀ r, (tgN r).val < 2 ^ Z) (ht0 : t0N.val < 2 ^ Z)
    (ho : ∀ r, (oN r).val < 2 ^ Z) :
    Prg.size CRule.sem (feedR m rN oN (ruleR Lr Lc Li m QtR gN CN wdN auxN tgN t0N oN)).val ≤
      m + m + ruleSz Lr Lc Li m Z + 1 := by
  have := size_ruleR_le Lr Lc Li m Q QtR gN CN wdN auxN tgN t0N oN hQ hg hC hwd haux htg ht0 ho
  simp only [feedR, val_bind, val_pure, size_feed, length_forC]
  omega

/-- The size of a program of the shape of the supply stage. -/
lemma size_supShape_le {dec hY fwd pre rev : List (Gate ℕ)} {feed : Prg CRule ℕ}
    {a b c d e x : ℕ} (hd : dec.length ≤ a) (hy : hY.length ≤ b) (hf : fwd.length ≤ c)
    (hp : pre.length ≤ d) (hr : rev.length ≤ e) (hx : Prg.size CRule.sem feed ≤ x) :
    Prg.size CRule.sem (.seq (.seq (.gates dec) (.seq (.seq (.gates hY) (.seq (.gates fwd)
      (.seq (.seq (.gates pre) (.seq feed (.gates pre.reverse))) (.gates fwd.reverse))))
      (.gates dec.reverse))) (.gates rev)) ≤ 2 * a + b + 2 * c + 2 * d + e + x + 16 := by
  simp only [size_seq, size_gates, List.length_reverse]
  omega

/-- **The size bound of the supply stage**: the decoders, the Hadamards, the copies, the bank
preparation (each with its reversal), the reversal of the triples, and the consumption (two
registers of `2 Rb w` wires and its correction rule). -/
def supSz (N : SupN) (Z : ℕ) : ℕ :=
  2 * ((2 ^ (N.g + 1) - 1) + (2 ^ (N.k + 1) - 1)) + N.B * N.s * 3 * (N.w + N.w) +
    2 * (6 * (N.q * N.q) + N.B * N.s * (N.w + N.w) * (3 * (N.q * N.q) + 2 * N.q)) +
    2 * (2 * (nEv N.q (N.B * N.s) * N.w) + BatchW.ancN N.rk N.Rb * N.M +
      2 * (N.w * (2 * nEv N.q (N.B * N.s) + 6 * (N.rk * 2 ^ N.rk) + 3 * N.Rb))) +
    3 * (N.B * N.s * (3 * (N.w + N.w))) +
    (N.m + N.m + ruleSz N.Lr N.Lc N.Li N.m Z + 1) + 16

/-- **The size of the counted supply stage**, for families with values below `2^Z` and a
correction table in the layout of `CRule.ofAbs`. -/
theorem size_supR_le (N : SupN) (F : SupF) {Z : ℕ}
    (Q : Bits (Fin N.Lr) → Bits (Fin N.Lc) → Bits (Fin N.Li) → Matrix (Fin N.m) (Fin N.m) (ZMod 2))
    (hQ : F.Qt.val = qTab Q) (he : ∀ r, (F.e r).val < 2 ^ Z) (hs : ∀ r, (F.s r).val < 2 ^ Z)
    (hiG : ∀ r, (F.iG r).val < 2 ^ Z) (hiC : ∀ r, (F.iC r).val < 2 ^ Z)
    (hwd : ∀ r, (F.wd r).val < 2 ^ Z) (hax : F.ax.val < 2 ^ Z) (htg : ∀ r, (F.tg r).val < 2 ^ Z)
    (ht0 : F.tg0.val < 2 ^ Z) :
    Prg.size CRule.sem (supR N F).val ≤ supSz N Z := by
  simp only [supR, val_bind, val_pure, reverseC_val, addN_val, mulC_val, Supply.nEvR_val]
  refine (size_supShape_le (length_decR _ _ _ _ _ _ _ _).le (length_hYR _ _ _ _ _).le
    (Supply.length_fwdR _ _ _ _ _).le (length_preR_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (Level.RRev.length_revGR_le _ _ _ _ _)
    (size_feedR_le (Z := Z) Q _ _ _ _ _ _ _ _ _ hQ hiG hiC hwd hax htg ht0
      (bankRegR_bankPl_lt (bkR_val_lt he hs)))).trans le_rfl

/-! ### The mode, the node and the words -/

lemma length_hSelR (q4N : ℕ → Cnt ℕ) : (Gen.Level.NodeLay.hSelR q4N).val.length = 4 :=
  length_forC_val _ _

lemma length_gPreGR (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (wa we : ℕ) (anGN : ℕ → Cnt ℕ) :
    (Gen.Level.NodeLay.gPreGR h j nCW q4N wa we anGN).val.length = 10 := by
  simp only [Gen.Level.NodeLay.gPreGR, val_bind, litC_val, length_grPre]

lemma length_gPostGR (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (wa we : ℕ) (anGN : ℕ → Cnt ℕ) :
    (Gen.Level.NodeLay.gPostGR h j nCW q4N wa we anGN).val.length = 10 := by
  simp only [Gen.Level.NodeLay.gPostGR, val_bind, litC_val, length_grPost]

lemma length_sfLR (q4N : ℕ → Cnt ℕ) (we : ℕ) (anSN : ℕ → Cnt ℕ) :
    (Gen.Level.NodeLay.sfLR q4N we anSN).val.length = 14 := by
  simp only [Gen.Level.NodeLay.sfLR, val_bind, litC_val, length_sfG]

/-- The size of the counted invocation in its mode: the body and the two enable blocks. -/
lemma size_modeR (mdN : ℕ → Cnt ℕ) (enN : Cnt ℕ) (body : Cnt (Prg CRule ℕ)) :
    Prg.size CRule.sem (modeR mdN enN body).val = Prg.size CRule.sem body.val + 8 := by
  simp only [modeR, val_bind, val_pure, size_seq, size_gates, Gen.Level.length_enGR]
  omega

/-- The size of the counted node wrapper: the two words, the core and `52`. -/
lemma size_nodeR (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (waN weN : Cnt ℕ) (anSN anGN : ℕ → Cnt ℕ)
    (w1 core w2 : Cnt (Prg CRule ℕ)) :
    Prg.size CRule.sem (nodeR h j nCW q4N waN weN anSN anGN w1 core w2).val =
      Prg.size CRule.sem w1.val + Prg.size CRule.sem core.val + Prg.size CRule.sem w2.val + 52 := by
  simp only [nodeR, val_bind, val_pure, size_seq, size_gates, appendC_val, List.length_append,
    length_hSelR, length_gPreGR, length_gPostGR, length_sfLR]
  omega

/-- The gate count bound of the coherent word circuit (`Walsh.WG.length_fullWR_le`). -/
def wSz (u β t : ℕ) : ℕ :=
  (8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) + (u + β)) + 8

/-- The size bound of a counted basis word around a seed load of `n` bits from tables with labels
`Lr`, `Lc`, `Li`. -/
def wordSz (u β t Lr Lc Li n : ℕ) : ℕ :=
  2 * (6 * (2 ^ Lr * 2 ^ Li * (2 ^ Lc * n)) + 2 ^ Lc * n) + wSz u β t + 3

/-- The size of a counted basis word around a counted seed load. -/
lemma size_wordR_le (u β t : ℕ) (μN sdN datN scN : ℕ → Cnt ℕ) (weN : Cnt ℕ) (i : ℕ)
    (Lr Lc Li n : ℕ) (TR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (gN CN wdN : ℕ → Cnt ℕ) (aux : ℕ)
    (tgN : ℕ → Cnt ℕ) :
    Prg.size CRule.sem (wordR u β t μN sdN datN scN weN i
      (Ext.extReadR Lr Lc Li n TR gN CN wdN aux tgN)).val ≤ wordSz u β t Lr Lc Li n := by
  have h1 := Ext.length_extReadR_le Lr Lc Li n TR gN CN wdN aux tgN
  have h2 : (Walsh.WG.fullWSR u β t (Gen.Level.WordLay.plR u β t μN sdN datN scN)).val.length ≤
      wSz u β t := by
    simp only [Walsh.WG.fullWSR, val_bind]
    exact Walsh.WG.length_fullWR_le _ _
  simp only [wordR, val_bind, val_pure, size_gates, Gen.Level.WordLay.length_wordGR, wordSz]
  omega

/-! ### The core and the time slots -/

/-- The size of the counted core: the time slots, one node each and the final block. -/
lemma size_coreR_le (n X : ℕ) (G : ℕ → Cnt (Prg CRule ℕ))
    (hG : ∀ r, Prg.size CRule.sem (G r).val ≤ X) :
    Prg.size CRule.sem (coreR n G).val ≤ n * X + n + 1 := by
  rw [coreR_val_eq, size_chainD, List.length_map, List.length_finRange, List.map_map]
  have := List.sum_le_card_nsmul
    ((List.finRange n).map (Prg.size CRule.sem ∘ fun i : Fin n => (G i).val)) X
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hG _)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  omega

/-- The size of a counted time slot: the body and the two timestamp transpositions. -/
lemma size_tsR_le (n nw : ℕ) (tsN wkN : ℕ → Cnt ℕ) (wa we : ℕ) (ancN : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (body : Cnt (Prg CRule ℕ)) :
    Prg.size CRule.sem (tsR n nw tsN wkN wa we ancN t0R t1R body).val ≤
      Prg.size CRule.sem body.val + 2 * (8 * (n + nw) + 14) + 4 := by
  have h1 := TsCirc.length_tsCR_le n nw tsN wkN wa we ancN t0R t1R pAndR
  have h2 := TsCirc.length_tsCR_le n nw tsN wkN wa we ancN t0R t1R pAndNotR
  simp only [tsR, val_bind, val_pure, size_seq, size_gates]
  omega

/-- The gate count bound of the gates before a placed call (`CWg.preC`). -/
def pcB (O : CWgO) : ℕ := 2 * (8 * O.wn + 1) + 1 + (21 * O.h + 7 * (O.hj - O.h) + 198)

/-- The gate count bound of the gates after a placed call (`CWg.postC`). -/
def qcB (O : CWgO) : ℕ := 21 * O.h + 7 * (O.hj - O.h) + 203

lemma length_preCR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) (d : ℕ) :
    (Gen.Level.CWg.preCR O wR tR d).val.length ≤ pcB O := by
  have h1 := Gen.Level.CWg.length_reflLR_le O wR
  have h2 := Gen.Level.CWg.length_execPreR_le O wR false tR
  have h3 := Gen.Level.CWg.length_execPreR_le O wR true tR
  unfold pcB
  rcases d with _ | _ | d
  · simp only [Gen.Level.CWg.preCR]
    omega
  · simp only [Gen.Level.CWg.preCR, val_bind, appendC_val, List.length_append]
    omega
  · simp only [Gen.Level.CWg.preCR, val_bind, appendC_val, List.length_append]
    omega

lemma length_postCR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool) (d : ℕ) :
    (Gen.Level.CWg.postCR O wR tR d).val.length ≤ qcB O := by
  have h2 := Gen.Level.CWg.length_execPostR_le O wR false tR
  have h3 := Gen.Level.CWg.length_execPostR_le O wR true tR
  have h4 := Gen.Level.CWg.length_signLR O wR
  unfold qcB
  rcases d with _ | _ | d
  · simp only [Gen.Level.CWg.postCR]
    omega
  · simp only [Gen.Level.CWg.postCR]
    omega
  · simp only [Gen.Level.CWg.postCR, val_bind, appendC_val, List.length_append]
    omega

/-- The size of a counted elementary call: the placed call and the legalised gates around it. -/
lemma size_callR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) (d : ℕ) :
    Prg.size CRule.sem (callR O wR tR chP d).val ≤
      Prg.size CRule.sem (chP d).val + (3 * pcB O + 3 * qcB O + 4) := by
  have h1 := Gen.Level.CWg.length_legalListR_le (Gen.Level.CWg.preCR O wR tR d).val
  have h2 := Gen.Level.CWg.length_legalListR_le (Gen.Level.CWg.postCR O wR tR d).val
  have h3 := length_preCR_le O wR tR d
  have h4 := length_postCR_le O wR tR d
  simp only [callR, Gen.Level.CWg.preLegalR, Gen.Level.CWg.postLegalR, val_bind, val_pure,
    size_seq, size_gates]
  omega

/-- The size of the counted elementary colour circuit: the three calls. -/
lemma size_colourR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) {X : ℕ} (hX : ∀ d, Prg.size CRule.sem (chP d).val ≤ X) :
    Prg.size CRule.sem (colourR O wR tR chP).val ≤
      3 * X + (3 * (3 * pcB O + 3 * qcB O + 4) + 4) := by
  have h0 := size_callR_le O wR tR chP 0
  have h1 := size_callR_le O wR tR chP 1
  have h2 := size_callR_le O wR tR chP 2
  have e0 := hX 0
  have e1 := hX 1
  have e2 := hX 2
  simp only [colourR, val_bind, val_pure, size_seq, size_gates, List.length_nil]
  omega

/-- The size of the counted colour circuit of a time slot: the colour circuit and the shifts. -/
lemma size_slotR_le (O : CWgO) (wR : ℕ → Cnt ℕ) (kr : ℕ) (δR tR : ℕ → Cnt Bool)
    (chP : ℕ → Cnt (Prg CRule ℕ)) {X : ℕ} (hX : ∀ d, Prg.size CRule.sem (chP d).val ≤ X) :
    Prg.size CRule.sem (slotR O wR kr δR tR chP).val ≤
      3 * X + (3 * (3 * pcB O + 3 * qcB O + 4) + 4 + 2 * O.h + 4) := by
  have h1 := size_colourR_le O wR tR chP hX
  have h2 := Gen.Level.CWg.length_shGR_le O wR kr δR
  simp only [slotR, val_bind, val_pure, size_seq, size_gates]
  omega

/-- **The size bound of a time slot without its child calls.** -/
def slotSz (n nw : ℕ) (O : CWgO) : ℕ :=
  3 * (3 * pcB O + 3 * qcB O + 4) + 4 + 2 * O.h + 4 + 3 + 2 * (8 * (n + nw) + 14) + 4

/-- The selected child description has size at most `Sc + 1`. -/
lemma size_chSel_le {n : ℕ} (chG : Fin n → CallRec.NGen) {Z Sc : ℕ}
    (hch : ∀ i, CallRec.SizeLE Z (chG i) Sc) (r : ℕ) (gR' : ℕ → Cnt ℕ)
    (hg' : ∀ x, (gR' x).val < 2 ^ Z) : Prg.size CRule.sem (chSel chG r gR').val ≤ Sc + 1 := by
  unfold chSel
  split
  · exact (hch _ _ hg').trans (Nat.le_succ _)
  · simp

/-- **The size of a counted time slot**: three child descriptions and `slotSz`. -/
lemma size_slotG_le (S : ISz) (O : CWgO) (nS o6 wa we : ℕ) (R : IRk) (D : IPl)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) (gR : ℕ → Cnt ℕ) {Z Sc : ℕ}
    (hg : ∀ x, (gR x).val < 2 ^ Z) (hch : ∀ i, CallRec.SizeLE Z (chG i) Sc) (r : ℕ) :
    Prg.size CRule.sem (slotG S O nS o6 wa we R D chG gR r).val ≤ 3 * Sc + slotSz S.hc S.nw O := by
  simp only [slotG, val_bind]
  refine (size_tsR_le _ _ _ _ _ _ _ _ _ _).trans ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (size_slotR_le _ _ _ _ _ _ (X := Sc + 1) fun d => ?_) _) _) ?_
  · split
    · exact size_chSel_le chG hch r _ fun x => by
        simp only [val_bind, numC]
        exact hg _
    · simp
  · unfold slotSz
    omega

/-! ### The invocation -/

/-- **The size bound of the description of an invocation** without its child descriptions: the
enable blocks, the label preparation and its reversal, the supply stage, the node wrapper with
its two words, and the core with `2^{hc}` time slots. -/
def sizeI (S : ISz) (Z : ℕ) : ℕ :=
  2 * ((2 ^ (S.Li + S.Lin1 + 1 + 1) - 1) + 2 ^ S.Lr * 2 ^ (S.Li + S.Lin1 + 1)) + 13 +
    supSz ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g, S.k⟩ Z + 52 +
    2 * wordSz S.u S.β S.t S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS +
    (2 ^ S.hc * slotSz S.hc S.nw (CWgO.ofN S.cw) + 2 ^ S.hc + 1)

/-- **The size of the description of an invocation** (`CallRec.SizeLE`): for every numbering
with values below `2^Z`, at most `sizeI S Z` plus the sizes of the `3 · 2^{hc}` child
descriptions, when the correction table is in the layout of `CRule.ofAbs`. -/
theorem invR_sizeLE (S : ISz) (R : IRk) (D : IPl) (T : IDs)
    (chG : Fin (2 ^ S.hc) → CallRec.NGen) {Z Sc : ℕ}
    (Q : Bits (Fin S.Lr) → Bits (Fin S.Lc) → Bits (Fin S.Li) →
      Matrix (Fin (S.Rb * S.w + S.Rb * S.w)) (Fin (S.Rb * S.w + S.Rb * S.w)) (ZMod 2))
    (hQ : T.Qt.val = qTab Q) (hch : ∀ i, CallRec.SizeLE Z (chG i) Sc) :
    CallRec.SizeLE Z (invR S R D T chG) (sizeI S Z + 3 * 2 ^ S.hc * Sc) := by
  intro gR hg
  have hn : ∀ x : Cnt ℕ, (numC gR x).val < 2 ^ Z := fun x => by
    simp only [numC, val_bind]
    exact hg _
  have hsup := size_supR_le ⟨S.Lr, S.Lc, S.Li, S.M, S.q, S.nb, 2 ^ S.hc, S.w, S.Rb, S.rk, S.g, S.k⟩
    (supFam R D T gR) Q hQ (fun _ => hn _) (fun _ => hn _) (fun _ => hn _) (fun _ => hn _)
    (fun _ => hn _) (hn _) (fun _ => hn _) (hn _)
  have hw0 := size_wordR_le S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
    (pure (numC gR R.en).val) 0 S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS (T.sd 0) (nm gR R.g)
    (nm gR R.iC) (nm gR R.swd) (numC gR R.sax).val (nm gR R.wsd)
  have hw1 := size_wordR_le S.u S.β S.t (nm gR R.wmu) (nm gR R.wsd) (nm gR R.dat) (nm gR R.wsc)
    (pure (numC gR R.en).val) 1 S.Lr S.Lc (S.Li + S.Lin1 + 1) S.rS (T.sd 1) (nm gR R.g)
    (nm gR R.iC) (nm gR R.swd) (numC gR R.sax).val (nm gR R.wsd)
  have hcore := size_coreR_le (2 ^ S.hc) (3 * Sc + slotSz S.hc S.nw (CWgO.ofN S.cw)) _
    (size_slotG_le S (CWgO.ofN S.cw) (2 ^ S.hc) (S.hc + 6) (numC gR (R.md 1)).val
      (numC gR R.en).val R D chG gR hg hch)
  have e : 2 ^ S.hc * (3 * Sc + slotSz S.hc S.nw (CWgO.ofN S.cw)) =
      3 * 2 ^ S.hc * Sc + 2 ^ S.hc * slotSz S.hc S.nw (CWgO.ofN S.cw) := by ring
  simp only [invR, val_bind, val_pure, addN_val, pow2C_val, Gen.Level.CWg.offC_val, size_modeR,
    size_seq, size_gates, reverseC_val, List.length_reverse, length_gPrepR, size_nodeR]
  unfold sizeI
  omega

section Inst

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]
  (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (R : IRk) (D : IPl) {T : IDs}

/-- **The size of the description of the invocation of `P` at height `h + 1`**
(`CallRec.SizeLE`), in the form of the recursion `CallRec.sizeLE_genCall`: at most
`sizeI (ISz.of …) Z` plus `3 · 2^{hc}` times the size bound of the child descriptions. -/
theorem invR_sizeLE_I (hQ : T.Qt.val = qTab (QI P hl h Lr Lc Li desc))
    (chG : Fin (2 ^ hcL l h) → CallRec.NGen) {Z Sc : ℕ}
    (hch : ∀ i, CallRec.SizeLE Z (chG i) Sc) :
    CallRec.SizeLE Z (invR (ISz.of P h Lr Lc Li Scc) R D T chG)
      (sizeI (ISz.of P h Lr Lc Li Scc) Z + 3 * 2 ^ hcL l h * Sc) :=
  invR_sizeLE (ISz.of P h Lr Lc Li Scc) R D T chG (QI P hl h Lr Lc Li desc) hQ hch

end Inst

end InvG

end Gen

end Graded
