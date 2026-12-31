import GradedSynthesis.Gen.CRule

/-!
# Legalised descriptions (Theorem 2.2)

The selection circuit of Proposition 3.1(ii) is the legalised root circuit (`Circ.legal`: `CZ` on
distinct wires becomes `H · CNOT · H`, gates with repeated wires are simplified), and the
legalisation also acts on the corrections of its phase-state consumptions. This file gives the
legalisation of descriptions.

* `Circ.legal_seq`, `Circ.legal_ofList`, `Circ.legal_loopC`, `Circ.legal_feedWith`: the
  legalisation commutes with the combinators of descriptions; a consumption whose data and
  resource registers are disjoint wire by wire is legalised by legalising its corrections.
* `LRule`: a correction rule with a legalisation flag; `LRule.sem`: its semantics, the
  corrections of the rule, legalised by the counted `Gen.legalR` when the flag is set, with the
  cost bound `lbound` (the wires of the corrections are below `2^{size}`: `CRule.corr_wires_lt`).
* `Prg.legalP d`: the legalised description (gate blocks legalised, flags set), and
  `Prg.circ_legalP`: it expands to the legalisation of the expansion of `d` when every
  consumption of `d` has matching registers (`Prg.FeedOK`); `Prg.liftP`: a description with all
  flags unset, `Prg.circ_liftP`; `Prg.legalPC`: the counted legalisation, with its value and its
  cost for descriptions whose wires are below `B` (`Prg.WireBound`).
-/

namespace Graded

open Gen Exec

namespace Circ

variable {ι : Type*} [DecidableEq ι]

lemma legal_seq : ∀ (c d : Circ ι), Circ.legal (c.seq d) = (Circ.legal c).seq (Circ.legal d)
  | stop, d => rfl
  | gate g c, d => by
    show Circ.seq (Circ.ofList g.legal) (Circ.legal (c.seq d)) = _
    rw [legal_seq c d]
    simp only [Circ.legal, Circ.seq_assoc]
  | meas i c₀ c₁, d => by
    show Circ.meas i (Circ.legal (c₀.seq d)) (Circ.legal (c₁.seq d)) = _
    rw [legal_seq c₀ d, legal_seq c₁ d]
    rfl

lemma legal_ofList : ∀ (l : List (Gate ι)),
    Circ.legal (Circ.ofList l) = Circ.ofList (l.flatMap Gate.legal)
  | [] => rfl
  | g :: l => by
    show Circ.seq (Circ.ofList g.legal) (Circ.legal (Circ.ofList l)) = _
    rw [legal_ofList l, List.flatMap_cons, Circ.ofList_append]

lemma legal_loopC (c : Circ ι) : ∀ n, Circ.legal (loopC c n) = loopC (Circ.legal c) n
  | 0 => rfl
  | n + 1 => by
    show Circ.legal (c.seq (loopC c n)) = (Circ.legal c).seq (loopC (Circ.legal c) n)
    rw [legal_seq, legal_loopC c n]

lemma legal_measRegReset : ∀ (m : ℕ) (r : Fin m → ι) (k : Bits (Fin m) → Circ ι),
    Circ.legal (measRegReset m r k) = measRegReset m r fun s => Circ.legal (k s)
  | 0, r, k => rfl
  | m + 1, r, k => by
    show Circ.meas (r 0) (Circ.legal (measRegReset m _ _))
      (Circ.seq (Circ.ofList (Gate.x (r 0)).legal) (Circ.legal (measRegReset m _ _))) = _
    rw [legal_measRegReset m, legal_measRegReset m]
    rfl

/-- **A consumption is legalised by legalising its corrections**, when its data and resource
registers are disjoint wire by wire. -/
lemma legal_feedWith {m : ℕ} (r o : Fin m → ι) (corr : Bits (Fin m) → List (Gate ι))
    (h : ∀ i, o i ≠ r i) :
    Circ.legal (Circ.feedWith r o corr) =
      Circ.feedWith r o (fun s => (corr s).flatMap Gate.legal) := by
  unfold Circ.feedWith
  rw [legal_seq, legal_ofList, legal_measRegReset]
  have e : (cxReg o r).flatMap Gate.legal = cxReg o r := by
    unfold cxReg
    simp only [List.map_map]
    induction (List.finRange m) with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, ih, Function.comp_apply, cnotOf, Gate.legal,
        if_neg (h i)]
      rfl
  rw [e]
  congr 2
  funext s
  exact legal_ofList _

end Circ

namespace Gen

open Gen.Ext Gen.Bank

/-! ### The wires of the corrections of a rule -/

namespace CRule

variable (x : CRule)

lemma lt_two_pow_size_of_le {v n : ℕ} (h : Nat.size v ≤ n) : v < 2 ^ n :=
  lt_of_lt_of_le (Nat.lt_size_self v) (Nat.pow_le_pow_right (by norm_num) h)

lemma size_le_wlen {l : List ℕ} {v : ℕ} (hv : v ∈ l) : Nat.size v ≤ wlen l := by
  unfold wlen
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · omega
    · have := ih hv; omega

lemma getD_lt {l : List ℕ} {n : ℕ} (hl : wlen l ≤ n) (i : ℕ) : l.getD i 0 < 2 ^ n := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact lt_two_pow_size_of_le ((size_le_wlen (List.getElem_mem hi)).trans hl)
  · rw [List.getD_eq_default _ _ (by omega)]
    positivity

lemma wlen_g_le : wlen x.g ≤ x.size := by unfold size; omega
lemma wlen_C_le : wlen x.C ≤ x.size := by unfold size; omega
lemma wlen_wd_le : wlen x.wd ≤ x.size := by unfold size; omega
lemma wlen_c_le : wlen x.c ≤ x.size := by unfold size; omega
lemma wlen_o_le : wlen x.o ≤ x.size := by unfold size; omega
lemma aux_lt : x.aux < 2 ^ x.size := lt_two_pow_size_of_le (by unfold size; omega)
lemma c₀_lt : x.c₀ < 2 ^ x.size := lt_two_pow_size_of_le (by unfold size; omega)

lemma wires_map_val {n : ℕ} (g : Gate (Fin n)) : ∀ v ∈ (g.map Fin.val).wires, v < n := by
  cases g <;> simp [Gate.map, Gate.wires]

/-- **The wires of the corrections of a rule are below `2^{size}`.** -/
theorem corr_wires_lt (s : Bits (Fin x.m)) :
    ∀ g ∈ (x.corrC s).val, ∀ v ∈ g.wires, v < 2 ^ x.size := by
  set N := 2 ^ x.size
  have hg : ∀ r, x.g.getD r 0 < N := fun r => getD_lt x.wlen_g_le r
  have hC : ∀ r, x.C.getD r 0 < N := fun r => getD_lt x.wlen_C_le r
  have hwd : ∀ r, x.wd.getD r 0 < N := fun r => getD_lt x.wlen_wd_le r
  have hc : ∀ r, x.c.getD r 0 < N := fun r => getD_lt x.wlen_c_le r
  have ho : ∀ r, x.o.getD r 0 < N := fun r => getD_lt x.wlen_o_le r
  let g' : Bits (Fin x.Lr) × Bits (Fin x.Li) → Fin N := fun p => ⟨x.gf p, hg _⟩
  let C' : Bits (Fin x.Lc) → Fin N := fun l => ⟨x.Cf l, hC _⟩
  let wd' : Bits (Fin x.Lc) × Fin (x.m + 1) → Fin N := fun q => ⟨x.wdf q, hwd _⟩
  let c' : Fin x.m → Fin N := fun i => ⟨x.cf i, hc _⟩
  let o' : Fin x.m → Fin N := fun i => ⟨x.of i, ho _⟩
  let aux' : Fin N := ⟨x.aux, x.aux_lt⟩
  let c₀' : Fin N := ⟨x.c₀, x.c₀_lt⟩
  have hld := corrLoadR_val Fin.val x.Qf g' C' wd' aux' c' c₀' s x.QR x.gR x.CR x.wdR x.cR (x.sR s)
    (fun a l b i j => x.QR_val a l b i j)
    (fun j => by
      have hj : (j : ℕ) < x.m := j.isLt
      simp only [sR, val_bind, val_pure, dif_pos hj])
    (fun p => by simp only [gR, nthC_val]; rfl) (fun l => by simp only [CR, nthC_val]; rfl)
    (fun q => by simp only [wdR, nthC_val]; rfl) (fun i => by simp only [cR, nthC_val]; rfl)
  have h := wordCorrR_val Fin.val (Ext.corrLoad x.Qf g' C' wd' aux' c' c₀') c' c₀' o' s
    (fun s => corrLoadR x.Lr x.Lc x.Li x.m x.QR x.gR x.CR x.wdR x.aux x.cR x.c₀ (x.sR s))
    x.cR x.oR s hld (fun i => by simp only [cR, nthC_val]; rfl)
    (fun i => by simp only [oR, nthC_val]; rfl)
  intro g hg v hv
  have h' : (x.corrC s).val = _ := h
  rw [h'] at hg
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  exact wires_map_val g₀ v hv

/-- The number of correction gates of a rule. -/
lemma corrC_length_le (s : Bits (Fin x.m)) :
    (x.corrC s).val.length ≤ 2 * (6 * (x.tN * x.tN) + x.tN) + x.tN := by
  have h := x.corrLoadR_val_length s
  have hA := x.le_tN_A
  have hB := x.le_tN_B
  have hm := x.le_tN_m
  have hAB := Nat.mul_le_mul hA hB
  simp only [corrC, wordCorrR, val_bind, appendC_val, reverseC_val, List.length_append,
    List.length_reverse, length_wordApplyR]
  omega

end CRule

/-! ### Rules with a legalisation flag -/

/-- A correction rule with a legalisation flag. -/
abbrev LRule := Bool × CRule

lemma flatMapC_legalR_val (l : List (Gate ℕ)) :
    (flatMapC legalR l).val = l.flatMap Gate.legal := by
  rw [flatMapC_val]
  congr 1
  funext g
  have h := legalR_val (ι := ℕ) id Function.injective_id g
  have e : ∀ g : Gate ℕ, g.map id = g := Gate.map_id'
  rw [e] at h
  rw [h]
  have : Gate.map (id : ℕ → ℕ) = id := funext e
  rw [this, List.map_id]

lemma flatMapC_legalR_cost_le {Z : ℕ} (l : List (Gate ℕ)) (hl : ∀ g ∈ l, ∀ v ∈ g.wires, v < 2 ^ Z) :
    (flatMapC legalR l).cost ≤ l.length * (3 * cB Z + 8) := by
  refine flatMapC_cost_le _ l fun g hg => ?_
  have h1 := legalR_cost_le g (hl g hg)
  have h2 := length_legalR_le g
  omega

namespace LRule

/-- The counted corrections of a flagged rule. -/
def corrC (x : LRule) (s : Bits (Fin x.2.m)) : Cnt (List (Gate ℕ)) :=
  if x.1 then do
    let l ← x.2.corrC s
    flatMapC legalR l
  else x.2.corrC s

/-- The cost bound of the corrections of a flagged rule of size `n`. -/
def lbound (n : ℕ) : ℕ := CRule.cbound n + (2 * (6 * (n * n) + n) + n) * (3 * cB n + 8)

lemma corrC_cost_le (x : LRule) (s : Bits (Fin x.2.m)) : (corrC x s).cost ≤ lbound x.2.size := by
  unfold corrC lbound
  have h1 := x.2.corrC_cost_le s
  by_cases hx : x.1 = true
  · simp only [hx, if_true, cost_bind]
    have h2 := flatMapC_legalR_cost_le (Z := x.2.size) _ (x.2.corr_wires_lt s)
    have h3 := x.2.corrC_length_le s
    have hT := x.2.le_size_tN
    have h4 : (x.2.corrC s).val.length ≤ 2 * (6 * (x.2.size * x.2.size) + x.2.size) +
        x.2.size := by
      have := Nat.mul_le_mul hT hT; omega
    have h5 := Nat.mul_le_mul_right (3 * cB x.2.size + 8) h4
    omega
  · simp only [hx, Bool.false_eq_true, if_false]
    omega

/-- **The semantics of flagged rules.** -/
def sem : RuleSem LRule ℕ where
  m x := x.2.m
  corr x s := (corrC x s).val
  corrC x s := corrC x s
  corrC_val _ _ := rfl
  size x := x.2.size
  bound := lbound
  corrC_cost x s := corrC_cost_le x s

lemma sem_corr_false (x : CRule) (s : Bits (Fin x.m)) :
    sem.corr (false, x) s = CRule.sem.corr x s := by
  simp [sem, corrC, CRule.sem]

lemma sem_corr_true (x : CRule) (s : Bits (Fin x.m)) :
    sem.corr (true, x) s = (CRule.sem.corr x s).flatMap Gate.legal := by
  simp only [sem, corrC, if_true, val_bind, flatMapC_legalR_val, CRule.sem]

end LRule

/-! ### Legalised descriptions -/

namespace Prg

/-- Every consumption has registers of the length of its rule, disjoint wire by wire. -/
def FeedOK : Prg CRule ℕ → Prop
  | gates _ => True
  | feed r o x => r.length = x.m ∧ o.length = x.m ∧ ∀ i, o.getD i 0 ≠ r.getD i 0 ∨ x.m ≤ i
  | seq a b => FeedOK a ∧ FeedOK b
  | rep _ a => FeedOK a

/-- **The legalised description**: gate blocks legalised, legalisation flags set. -/
def legalP : Prg CRule ℕ → Prg LRule ℕ
  | gates l => gates (l.flatMap Gate.legal)
  | feed r o x => feed r o (true, x)
  | seq a b => seq (legalP a) (legalP b)
  | rep n a => rep n (legalP a)

/-- A description with all legalisation flags unset. -/
def liftP : Prg CRule ℕ → Prg LRule ℕ
  | gates l => gates l
  | feed r o x => feed r o (false, x)
  | seq a b => seq (liftP a) (liftP b)
  | rep n a => rep n (liftP a)

theorem circ_liftP : ∀ d : Prg CRule ℕ, circ LRule.sem (liftP d) = circ CRule.sem d
  | gates l => rfl
  | feed r o x => by
    simp only [liftP, circ]
    by_cases h : r.length = CRule.sem.m x ∧ o.length = CRule.sem.m x
    · have h' : r.length = LRule.sem.m (false, x) ∧ o.length = LRule.sem.m (false, x) := h
      rw [dif_pos h, dif_pos h']
      congr 1
    · have h' : ¬ (r.length = LRule.sem.m (false, x) ∧ o.length = LRule.sem.m (false, x)) := h
      rw [dif_neg h, dif_neg h']
  | seq a b => by simp only [liftP, circ, circ_liftP a, circ_liftP b]
  | rep n a => by simp only [liftP, circ, circ_liftP a]

/-- **A legalised description expands to the legalised expansion.** -/
theorem circ_legalP : ∀ d : Prg CRule ℕ, FeedOK d →
    circ LRule.sem (legalP d) = Circ.legal (circ CRule.sem d)
  | gates l, _ => (Circ.legal_ofList l).symm
  | feed r o x, ⟨hr, ho, hd⟩ => by
    have h : r.length = CRule.sem.m x ∧ o.length = CRule.sem.m x := ⟨hr, ho⟩
    have h' : r.length = LRule.sem.m (true, x) ∧ o.length = LRule.sem.m (true, x) := h
    simp only [legalP, circ, dif_pos h, dif_pos h']
    rw [Circ.legal_feedWith]
    · congr 1
      funext s
      exact LRule.sem_corr_true x s
    · intro i
      have hi : (i : ℕ) < x.m := i.isLt
      have hio : (i : ℕ) < o.length := by rw [ho]; exact hi
      have hir : (i : ℕ) < r.length := by rw [hr]; exact hi
      rcases hd i with h1 | h1
      · rw [List.getD_eq_getElem _ _ hio, List.getD_eq_getElem _ _ hir] at h1
        simpa [reg] using h1
      · omega
  | seq a b, ⟨ha, hb⟩ => by
    simp only [legalP, circ, circ_legalP a ha, circ_legalP b hb, Circ.legal_seq]
  | rep n a, ha => by
    simp only [legalP, circ, circ_legalP a ha, Circ.legal_loopC]

/-- All wires of the gate blocks and registers are below `B`. -/
def WireBound (B : ℕ) : Prg CRule ℕ → Prop
  | gates l => ∀ g ∈ l, ∀ v ∈ g.wires, v < B
  | feed r o _ => (∀ v ∈ r, v < B) ∧ ∀ v ∈ o, v < B
  | seq a b => WireBound B a ∧ WireBound B b
  | rep _ a => WireBound B a

/-- The number of gates in the gate blocks of a description (without repetition). -/
def nGates {ρ ι : Type*} : Prg ρ ι → ℕ
  | gates l => l.length
  | feed _ _ _ => 0
  | seq a b => nGates a + nGates b
  | rep _ a => nGates a

/-- **The counted legalisation** of a description. -/
def legalPC : Prg CRule ℕ → Cnt (Prg LRule ℕ)
  | gates l => do
    let l' ← flatMapC legalR l
    pure (gates l')
  | feed r o x => do tick 1; pure (feed r o (true, x))
  | seq a b => do
    let a' ← legalPC a
    let b' ← legalPC b
    tick 1
    pure (seq a' b')
  | rep n a => do
    let a' ← legalPC a
    tick 1
    pure (rep n a')

theorem legalPC_val : ∀ d : Prg CRule ℕ, (legalPC d).val = legalP d
  | gates l => by simp only [legalPC, legalP, val_bind, val_pure, flatMapC_legalR_val]
  | feed r o x => rfl
  | seq a b => by simp [legalPC, legalP, legalPC_val a, legalPC_val b]
  | rep n a => by simp [legalPC, legalP, legalPC_val a]

/-- **The cost of the legalisation** of a description with wires below `2^Z`. -/
theorem legalPC_cost_le {Z : ℕ} : ∀ d : Prg CRule ℕ, WireBound (2 ^ Z) d →
    (legalPC d).cost ≤ nGates d * (3 * cB Z + 8) + Prg.size CRule.sem d
  | gates l, h => by
    have := flatMapC_legalR_cost_le l h
    simp only [legalPC, cost_bind, cost_pure, nGates, Prg.size]
    omega
  | feed r o x, _ => by
    simp only [legalPC, cost_bind, cost_pure, cost_tick, nGates, Prg.size]
    omega
  | seq a b, ⟨ha, hb⟩ => by
    have h1 := legalPC_cost_le a ha
    have h2 := legalPC_cost_le b hb
    simp only [legalPC, cost_bind, cost_pure, cost_tick, nGates, Prg.size]
    nlinarith
  | rep n a, ha => by
    have h1 := legalPC_cost_le a ha
    simp only [legalPC, cost_bind, cost_pure, cost_tick, nGates, Prg.size]
    omega

end Prg

end Gen

end Graded
