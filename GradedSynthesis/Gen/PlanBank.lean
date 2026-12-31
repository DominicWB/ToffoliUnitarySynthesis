import GradedSynthesis.Gen.PlanPts

/-!
# Counted deterministic bank of Lemma 6.2 and its search

The deterministic bank `BankD.bankD q d T R M h` of Lemma 6.2 and the search `BankD.searchBank`
(Section 7.3) as counted computations (Theorem 2.2). The bank is returned as its **table on
ranks**: entry `a h + t` is the pair of positions of the tile `t` of group `a`
(`bankTab M h m`).

* `edgesLC`, `keyEC`, `classesLC`: the edges `|φ a · φ b| ≤ T` and their classes by centre and
  colour (`BankD.edgesL`, `BankD.keyE`, `BankD.classesL`), the points looked up in the list of
  points (`phiC`) and their colours in the coloured list (`colOfC`);
* `kBFromC`, `binSzFC`: the upward scan of the number of bins and the bin size
  (`BankD.kBFrom`, `BankD.binSzF`); `binConfSC`, `refineSC`, `refinedLC`: the refined classes
  (`BankD.refineS`, `BankD.refinedL`);
* `chunkCntC`, `chunkTabC`: the number of groups of `h` edges of a refined class and the table
  of these groups, which is the first `⌊#C/h⌋ h` edges of the class (`flatMap_chunksF`);
* `bankDC`: the bank (`bankDC_val`: the table of `BankD.bankD`); the first `M` groups are the
  first `M h` entries of the table of all groups (`take_flatMap_bank`);
* `atRC`, `searchBankC`: the search (`searchBankC_val`: the size and the table of
  `BankD.searchBank`).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Algo Graded.Bank

/-! ### Edges and classes -/

section Classes

variable {d : ℕ}

/-- The positions of an edge, as a pair of numbers. -/
def pr {R : ℕ} (e : Fin R × Fin R) : ℕ × ℕ := ((e.1 : ℕ), (e.2 : ℕ))

/-- **The counted point `a`** of a list of points: entry `a` (`0` if there is none). -/
def phiC {R : ℕ} (P : List (Fin d → ℤ)) (a : Fin R) : Cnt (Fin d → ℤ) := Gen.Bank.nthC 0 P a.1

@[simp] lemma phiC_val {R : ℕ} (P : List (Fin d → ℤ)) (a : Fin R) :
    (phiC P a).val = P.getD a.1 0 := Gen.Bank.nthC_val 0 P a.1

/-- **The counted edges** `|φ a · φ b| ≤ T` (`BankD.edgesL`), in lexicographic order. -/
def edgesLC (R : ℕ) (P : List (Fin d → ℤ)) (T : ℤ) : Cnt (List (Fin R × Fin R)) := do
  let L1 ← finRangeC R
  let L2 ← finRangeC R
  let Ps ← prodC L1 L2
  filterC (fun e => do
    let x ← phiC P e.1
    let y ← phiC P e.2
    let t ← dotC x y
    let a ← absZC t
    X.leZ a T) Ps

@[simp] lemma edgesLC_val (R : ℕ) (P : List (Fin d → ℤ)) (T : ℤ) :
    (edgesLC R P T).val = BankD.edgesL (fun a : Fin R => P.getD a.1 0) T := by
  simp only [edgesLC, val_bind, finRangeC_val, prodC_val, filterC_val, phiC_val, dotC_val,
    absZC_val, X.leZ_val, BankD.edgesL]

/-- **The counted key of an edge** (`BankD.keyE`): the centre and the colour of the left point. -/
def keyEC {R : ℕ} (P : List (Fin d → ℤ)) (A : List ((Fin d → ℤ) × ℕ)) (e : Fin R × Fin R) :
    Cnt ((Fin d → ℤ) × ℕ) := do
  let x ← phiC P e.1
  let y ← phiC P e.2
  let s ← vaddC x y
  let x' ← phiC P e.1
  let c ← colOfC veqC A x'
  pure (s, c)

@[simp] lemma keyEC_val {R : ℕ} (P : List (Fin d → ℤ)) (A : List ((Fin d → ℤ) × ℕ))
    (e : Fin R × Fin R) :
    (keyEC P A e).val = BankD.keyE (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) e := by
  simp only [keyEC, val_bind, val_pure, phiC_val, vaddC_val, colOfC_val veqC veqC_val,
    BankD.keyE]

/-- **The counted equality of two keys.** -/
def keqC (k k' : (Fin d → ℤ) × ℕ) : Cnt Bool := do
  let a ← veqC k.1 k'.1
  let b ← eqN k.2 k'.2
  pure (a && b)

@[simp] lemma keqC_val (k k' : (Fin d → ℤ) × ℕ) : (keqC k k').val = decide (k = k') := by
  simp only [keqC, val_bind, val_pure, veqC_val, eqN_val]
  by_cases h1 : k.1 = k'.1 <;> by_cases h2 : k.2 = k'.2 <;> simp [h1, h2, Prod.ext_iff]

/-- **The counted classes** (`BankD.classesL`): the edges grouped by their key. -/
def classesLC (R : ℕ) (P : List (Fin d → ℤ)) (A : List ((Fin d → ℤ) × ℕ)) (T : ℤ) :
    Cnt (List (List (Fin R × Fin R))) := do
  let E ← edgesLC R P T
  groupByC (keyEC P A) keqC E

@[simp] lemma classesLC_val (R : ℕ) (P : List (Fin d → ℤ)) (A : List ((Fin d → ℤ) × ℕ))
    (T : ℤ) : (classesLC R P A T).val =
      BankD.classesL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T := by
  simp only [classesLC, val_bind, edgesLC_val, BankD.classesL]
  exact groupByC_val _ _ keqC (keyEC_val P A) keqC_val _

end Classes

/-! ### Bins and refined classes -/

/-- **The counted upward scan for the number of bins** (`BankD.kBFrom`). -/
def kBFromC (R : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, k, _ => pure k
  | f + 1, k, p => do
    let k1 ← addN k 1
    let p2 ← addN p p
    let x ← mulC k1 p2
    let c ← ltC R x
    if c then pure k else kBFromC R f k1 p2

@[simp] lemma kBFromC_val (R : ℕ) : ∀ f k p, (kBFromC R f k p).val = BankD.kBFrom R f k p
  | 0, _, _ => rfl
  | f + 1, k, p => by
    simp only [kBFromC, val_bind, addN_val, mulC_val, ltC_val, BankD.kBFrom]
    by_cases h : (k + 1) * (2 * p) ≤ R
    · rw [if_pos h, ← kBFromC_val R f (k + 1) (2 * p), two_mul]
      simp only [show ¬ R < (k + 1) * (p + p) by rw [← two_mul]; omega, decide_false,
        Bool.false_eq_true, if_false]
    · rw [if_neg h]
      simp only [show R < (k + 1) * (p + p) by rw [← two_mul]; omega, decide_true, if_true,
        val_pure]

/-- **The counted bin size** (`BankD.binSzF`, equal to `BankD.binSz`). -/
def binSzFC (R : ℕ) : Cnt ℕ := do
  let k ← kBFromC R R 0 1
  let B ← pow2C k
  let s ← addN R B
  let s1 ← subC s 1
  divC s1 B

@[simp] lemma binSzFC_val (R : ℕ) : (binSzFC R).val = BankD.binSz R := by
  rw [← BankD.binSzF_eq]
  simp only [binSzFC, val_bind, kBFromC_val, pow2C_val, addN_val, subC_val, divC_val,
    BankD.binSzF, BankD.kBScan]

section Refine

variable {R : ℕ}

/-- **The counted conflict of two edges** for bins of `s` positions (`BankD.binConfS`). -/
def binConfSC (s : ℕ) (e e' : Fin R × Fin R) : Cnt Bool := do
  let a1 ← divC e.1 s
  let a2 ← divC e'.1 s
  let b1 ← eqN a1 a2
  let c1 ← divC e.2 s
  let c2 ← divC e'.2 s
  let b2 ← eqN c1 c2
  pure (b1 || b2)

@[simp] lemma binConfSC_val (s : ℕ) (e e' : Fin R × Fin R) :
    (binConfSC s e e').val = BankD.binConfS s e e' := by
  simp only [binConfSC, val_bind, val_pure, divC_val, eqN_val, BankD.binConfS]

/-- **The counted equality of two edges.** -/
def eqEC (e e' : Fin R × Fin R) : Cnt Bool := do
  let a ← eqN e.1 e'.1
  let b ← eqN e.2 e'.2
  pure (a && b)

@[simp] lemma eqEC_val (e e' : Fin R × Fin R) : (eqEC e e').val = decide (e = e') := by
  simp only [eqEC, val_bind, val_pure, eqN_val]
  by_cases h1 : e.1 = e'.1 <;> by_cases h2 : e.2 = e'.2 <;>
    simp [h1, h2, Prod.ext_iff, Fin.val_inj]

/-- **The counted refinement of a class** (`BankD.refineS`): the edges grouped by their greedy
colour for `binConfS s`. -/
def refineSC (s : ℕ) (C : List (Fin R × Fin R)) : Cnt (List (List (Fin R × Fin R))) := do
  let A ← gcolLC (binConfSC s) C
  groupByC (fun e => colOfC eqEC A e) (fun a b => eqN a b) C

@[simp] lemma refineSC_val (s : ℕ) (C : List (Fin R × Fin R)) :
    (refineSC s C).val = BankD.refineS s C := by
  simp only [refineSC, val_bind, gcolLC_val (BankD.binConfS s) (binConfSC s) (binConfSC_val s),
    BankD.refineS]
  exact groupByC_val _ _ _ (colOfC_val eqEC eqEC_val _) eqN_val _

end Refine

/-- **The counted refined classes** (`BankD.refinedL`): the bin size, the classes, and the
refinement of every class. -/
def refinedLC {d : ℕ} (R : ℕ) (P : List (Fin d → ℤ)) (A : List ((Fin d → ℤ) × ℕ)) (T : ℤ) :
    Cnt (List (List (Fin R × Fin R))) := do
  let s ← binSzFC R
  let cls ← classesLC R P A T
  flatMapC (refineSC s) cls

@[simp] lemma refinedLC_val {d : ℕ} (R : ℕ) (P : List (Fin d → ℤ))
    (A : List ((Fin d → ℤ) × ℕ)) (T : ℤ) : (refinedLC R P A T).val =
      BankD.refinedL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T := by
  simp only [refinedLC, val_bind, binSzFC_val, classesLC_val, flatMapC_val, refineSC_val,
    BankD.refinedL, BankD.binSzF_eq]

/-! ### Groups -/

section Groups

variable {R : ℕ}

/-- **The counted number of groups** of `h` edges of a class: `⌊#C / h⌋`. -/
def chunkCntC (h : ℕ) (C : List (Fin R × Fin R)) : Cnt ℕ := do
  let l ← lenC C
  divC l h

@[simp] lemma chunkCntC_val (h : ℕ) (C : List (Fin R × Fin R)) :
    (chunkCntC h C).val = C.length / h := by
  simp [chunkCntC]

/-- **The first `m` edges of a list, as pairs of numbers**, one operation per edge. -/
def takePrC : ℕ → List (Fin R × Fin R) → Cnt (List (ℕ × ℕ))
  | 0, _ => do
    tick 1
    pure []
  | _ + 1, [] => do
    tick 1
    pure []
  | m + 1, e :: C => do
    let r ← takePrC m C
    tick 1
    pure (pr e :: r)

@[simp] lemma takePrC_val : ∀ (m : ℕ) (C : List (Fin R × Fin R)),
    (takePrC m C).val = (C.take m).map pr
  | 0, _ => by simp [takePrC]
  | _ + 1, [] => by simp [takePrC]
  | m + 1, e :: C => by simp [takePrC, takePrC_val m C]

lemma takePrC_cost_le : ∀ (m : ℕ) (C : List (Fin R × Fin R)), (takePrC m C).cost ≤ C.length + 1
  | 0, _ => by simp [takePrC]
  | _ + 1, [] => by simp [takePrC]
  | m + 1, e :: C => by
    have := takePrC_cost_le m C
    simp only [takePrC, cost_bind, cost_tick, cost_pure, List.length_cons]
    omega

/-- **The counted table of the groups** of `h` edges of a class: its first `⌊#C/h⌋ h` edges. -/
def chunkTabC (h : ℕ) (C : List (Fin R × Fin R)) : Cnt (List (ℕ × ℕ)) := do
  let l ← lenC C
  let k ← divC l h
  let m ← mulC k h
  takePrC m C

@[simp] lemma chunkTabC_val (h : ℕ) (C : List (Fin R × Fin R)) :
    (chunkTabC h C).val = (C.take (C.length / h * h)).map pr := by
  simp [chunkTabC]

/-- **A counted sum** of a list of numbers, one counted addition per entry. -/
def sumNC : List ℕ → Cnt ℕ
  | [] => pure 0
  | a :: l => do
    let s ← sumNC l
    addN a s

@[simp] lemma sumNC_val : ∀ l : List ℕ, (sumNC l).val = l.sum
  | [] => rfl
  | a :: l => by simp [sumNC, sumNC_val l]

/-- **A counted prefix** of a list, one operation per cell. -/
def takeC {α : Type} : ℕ → List α → Cnt (List α)
  | 0, _ => do
    tick 1
    pure []
  | _ + 1, [] => do
    tick 1
    pure []
  | m + 1, a :: l => do
    let r ← takeC m l
    tick 1
    pure (a :: r)

@[simp] lemma takeC_val {α : Type} : ∀ (m : ℕ) (l : List α), (takeC m l).val = l.take m
  | 0, _ => by simp [takeC]
  | _ + 1, [] => by simp [takeC]
  | m + 1, a :: l => by simp [takeC, takeC_val m l]

lemma takeC_cost_le {α : Type} : ∀ (m : ℕ) (l : List α), (takeC m l).cost ≤ m + 1
  | 0, _ => by simp [takeC]
  | _ + 1, [] => by simp [takeC]
  | m + 1, a :: l => by
    have := takeC_cost_le m l
    simp only [takeC, cost_bind, cost_tick, cost_pure]
    omega

end Groups

/-! ### The table of the groups -/

/-- **The table of a bank on ranks**: entry `a h + t` is the pair of positions of tile `t` of
group `a`. -/
def bankTab {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) : List (ℕ × ℕ) :=
  (List.finRange M).flatMap fun a => (List.finRange h).map fun t => pr (m a t)

lemma length_bankTab {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) :
    (bankTab m).length = M * h := by
  simp [bankTab, List.length_flatMap]

/-- The entries of a concatenation of lists of a common length `h`. -/
lemma getElem?_flatMap_uniform {α β : Type} (f : α → List β) (h : ℕ) :
    ∀ (L : List α), (∀ a ∈ L, (f a).length = h) → ∀ (i t : ℕ) (hi : i < L.length), t < h →
      (L.flatMap f)[i * h + t]? = (f L[i])[t]?
  | [], _, i, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: L, hf, 0, t, _, ht => by
    rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left (by rw [hf a List.mem_cons_self]; exact ht)]
    rfl
  | a :: L, hf, i + 1, t, hi, ht => by
    have ha := hf a List.mem_cons_self
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [ha]; nlinarith), ha,
      show (i + 1) * h + t - h = i * h + t by rw [Nat.succ_mul]; omega]
    exact getElem?_flatMap_uniform f h L (fun b hb => hf b (List.mem_cons_of_mem _ hb)) i t
      (by simpa using hi) ht

/-- **The entries of the table of a bank.** -/
lemma getElem?_bankTab {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (a : Fin M)
    (t : Fin h) : (bankTab m)[a.1 * h + t.1]? = some (pr (m a t)) := by
  unfold bankTab
  rw [getElem?_flatMap_uniform _ h (List.finRange M) (fun b _ => by simp) a t (by simp) t.2]
  simp [List.getElem_finRange]

lemma getD_bankTab {R M h : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (a : Fin M) (t : Fin h) :
    (bankTab m).getD (a.1 * h + t.1) (0, 0) = (((m a t).1 : ℕ), ((m a t).2 : ℕ)) := by
  rw [List.getD_eq_getElem?_getD, getElem?_bankTab]
  rfl

/-- **The groups of a class, tabulated, are its first `⌊#C/h⌋ h` entries.** -/
lemma flatMap_chunksF {β γ : Type} (h : ℕ) (L : List β) (f : β → γ) :
    (BankD.chunksF h L).flatMap (fun g => List.ofFn (f ∘ g)) =
      (L.take (L.length / h * h)).map f := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L.length / h * h
  · have hh : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · subst h0; simp at hi
      · exact h0
    have hj : i / h < (BankD.chunksF h L).length := by
      rw [BankD.length_chunksF]; exact (Nat.div_lt_iff_lt_mul hh).2 hi
    have e : i / h * h + i % h = i := Nat.div_add_mod' i h
    have hL : i < L.length := lt_of_lt_of_le hi (Nat.div_mul_le_self _ _)
    rw [← e, getElem?_flatMap_uniform _ h _ (fun g _ => by simp) (i / h) (i % h) hj
      (Nat.mod_lt _ hh), e]
    rw [List.getElem?_map, List.getElem?_take, if_pos hi]
    simp only [BankD.chunksF, List.getElem_ofFn]
    rw [List.getElem?_ofFn]
    simp only [Nat.mod_lt _ hh, ↓reduceDIte, Function.comp_apply]
    rw [List.getElem?_eq_getElem hL]
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    simp only [e]
  · rw [List.getElem?_eq_none, List.getElem?_eq_none]
    · simp only [List.length_map, List.length_take]; omega
    · rw [List.length_flatMap]
      simp only [List.length_ofFn, BankD.chunksF, List.map_ofFn, Function.comp_def,
        List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega

/-- **The first `M` groups of a list of groups, tabulated, are the first `M h` entries of the
table of all the groups.** -/
lemma take_flatMap_bank {R h : ℕ} : ∀ (M : ℕ) (G : List (Fin h → Fin R × Fin R))
    (hM : M ≤ G.length), (G.flatMap fun g => List.ofFn (pr ∘ g)).take (M * h) =
      bankTab (BankD.bankOfL G hM)
  | 0, G, _ => by simp [bankTab]
  | M + 1, [], hM => by simp at hM
  | M + 1, g :: G, hM => by
    have hM' : M ≤ G.length := by simp only [List.length_cons] at hM; omega
    have ih := take_flatMap_bank M G hM'
    rw [List.flatMap_cons, List.take_append, List.length_ofFn,
      List.take_of_length_le (by rw [List.length_ofFn]; nlinarith),
      show (M + 1) * h - h = M * h by rw [Nat.succ_mul, Nat.add_sub_cancel], ih]
    unfold bankTab
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.ofFn_eq_map]
    rfl

/-! ### The bank -/

/-- **The counted deterministic bank** (`BankD.bankD`), returned as its table on ranks: the
points, the test of their number, the colouring, the refined classes, the number of groups, the
table of all the groups, and its first `M h` entries if there are at least `M` groups. -/
def bankDC (q d : ℕ) (T : ℤ) (R M h : ℕ) : Cnt (Option (List (ℕ × ℕ))) := do
  let P ← ptsLC q d T R
  let n ← lenC P
  let e ← eqN n R
  if e then do
    let A ← gcolLC (ballConfC T) P
    let rf ← refinedLC R P A T
    let cs ← mapC (chunkCntC h) rf
    let g ← sumNC cs
    let tab ← flatMapC (chunkTabC h) rf
    let c ← ltC g M
    if c then pure none else do
      let mh ← mulC M h
      let t ← takeC mh tab
      pure (some t)
  else pure none

lemma length_groupsD (q d : ℕ) (T : ℤ) (R h : ℕ) :
    (BankD.groupsD q d T R h).length =
      ((BankD.refinedL (BankD.phiD q d T R) (BankD.colD q d T R) T).map
        fun C => C.length / h).sum := by
  simp only [BankD.groupsD, BankD.groupsL, List.length_flatMap, BankD.length_chunksF]

lemma tab_groupsD (q d : ℕ) (T : ℤ) (R h : ℕ) :
    (BankD.refinedL (BankD.phiD q d T R) (BankD.colD q d T R) T).flatMap
        (fun C => (C.take (C.length / h * h)).map pr) =
      (BankD.groupsD q d T R h).flatMap (fun g => List.ofFn (pr ∘ g)) := by
  simp only [BankD.groupsD, BankD.groupsL, List.flatMap_assoc, flatMap_chunksF]

/-- **The counted bank is the table of the deterministic bank of Lemma 6.2.** -/
theorem bankDC_val (q d : ℕ) (T : ℤ) (R M h : ℕ) :
    (bankDC q d T R M h).val = (BankD.bankD q d T R M h).map bankTab := by
  rw [BankD.bankD_eq]
  simp only [bankDC, val_bind, ptsLC_val, lenC_val, eqN_val]
  by_cases hP : (BankD.ptsL q d T R).length = R
  · simp only [hP, decide_true, if_true, val_bind,
      gcolLC_val (BankD.ballConf T) (ballConfC T) (ballConfC_val T), refinedLC_val, mapC_val,
      chunkCntC_val, sumNC_val, flatMapC_val, chunkTabC_val, ltC_val]
    have hG := length_groupsD q d T R h
    have ht := tab_groupsD q d T R h
    have e1 : (fun a : Fin R => (BankD.ptsL q d T R).getD a.1 0) = BankD.phiD q d T R := rfl
    have e2 : BankD.colOf (BankD.gcolL (BankD.ballConf T) (BankD.ptsL q d T R)) =
        BankD.colD q d T R := rfl
    rw [e1, e2, ← hG, ht]
    by_cases hM : M ≤ (BankD.groupsD q d T R h).length
    · rw [dif_pos hM]
      simp only [show ¬ (BankD.groupsD q d T R h).length < M by omega, decide_false,
        Bool.false_eq_true, if_false, val_bind, mulC_val, takeC_val, val_pure, Option.map_some,
        take_flatMap_bank M _ hM]
    · rw [dif_neg hM]
      simp only [show (BankD.groupsD q d T R h).length < M by omega, decide_true, if_true,
        val_pure, Option.map_none]
  · simp [hP]

/-! ### The search -/

/-- **The counted search at one size `R`** (`BankD.atR`): the dimensions `d = 1, …, D` and the
thresholds `T = 0, …, d q²`, in order, until a bank is found. -/
def atRC (q D M h R : ℕ) : Cnt (Option (List (ℕ × ℕ))) := do
  let js ← Gen.rangeC D
  findSomeC (fun j => do
    let d ← addN j 1
    let q2 ← mulC q q
    let b ← mulC d q2
    let n ← addN b 1
    let ts ← Gen.rangeC n
    findSomeC (fun t : ℕ => bankDC q d (t : ℤ) R M h) ts) js

theorem atRC_val (q D M h R : ℕ) : (atRC q D M h R).val = (BankD.atR q D M h R).map bankTab := by
  simp only [atRC, val_bind, rangeC_val', findSomeC_val, addN_val, mulC_val, bankDC_val,
    BankD.atR, BankD.firstNat, BankD.findSome?_map_option, sq]

/-- **The counted search for the bank of Lemma 6.2** (`BankD.searchBank`): the sizes
`R = ⌈√(Mh)⌉, …, 2⌈√(Mh)⌉` in order, at each size the counted search `atRC`; the size and the
table of the first bank found. -/
def searchBankC (q M h : ℕ) : Cnt (Option (ℕ × List (ℕ × ℕ))) := do
  let n ← mulC M h
  let lo ← ceilSqrtC n
  let L ← logTwoC n
  let D ← addN L 1
  let lo1 ← addN lo 1
  let is ← Gen.rangeC lo1
  findSomeC (fun i => do
    let R ← addN lo i
    let r ← atRC q D M h R
    pure (r.map fun t => (R, t))) is

/-- **The counted search returns the size and the table of the bank found by the search of
Lemma 6.2.** -/
theorem searchBankC_val (q M h : ℕ) :
    (searchBankC q M h).val = (BankD.searchBank q M h).map fun x => (x.1, bankTab x.2) := by
  simp only [searchBankC, val_bind, mulC_val, ceilSqrtC_val, logTwoC_val, addN_val, rangeC_val',
    findSomeC_val, atRC_val, val_pure, BankD.searchBank, BankD.firstR, BankD.firstNat,
    BankD.findSome?_map_option, Option.map_map]
  rfl

end Plan

end Gen

end Graded
