import GradedSynthesis.Gen.RootPrg
import GradedSynthesis.Algo.SoundX

/-!
# The description of the circuit returned by the compiler (Theorem 2.2)

The circuit returned by the compiler of Theorem 2.2 for program descriptions `xs` is the
amplified word `Amp.cAmp (selX N p xs)` of Lemma 9.2 around the explicit selection circuit
`selX N p xs` (Proposition 3.1(ii)): the legalised root circuit `Level.RtSel.rootCirc` of
Section 7.5, its persistent wires placed on the interface (`RtSel.ePWS` with the explicit
numberings `Round.eDataX`, `Round.ωX`) and its temporaries numbered by their ranks (`Algo.eTX`).
This file generates its compact description (`Gen.Prg LRule ℕ`) with the wires numbered by their
ranks in the amplified word.

* `selPermR`, `selPermR_val`: the rank of `Sum.map (ePWS D σ ω L) id (Sum.map id e v)` from the
  rank of a wire `v` of the root: the identity on the mode wires and the label (`selPermR_lo`)
  and on the temporaries (`selPermR_hi`, `rk_selPerm_temp`), and on the persistent wires of the
  program `WWL ⊕ DWL` the exchange of the two blocks, data wires first, then work wires
  (`selPermR_wk`, `selPermR_dt`);
* `gX`, `gX_injective`: the numbering of the root's wires by the ranks of the wires of the
  amplified word, `rk ∘ Amp.fSel ∘ Sum.map (ePWS …) id ∘ Sum.map id eTX`; `selNumR`,
  **`selNumR_val`**: its counted version (`selPermR`, then the layout `Amp.fSelR`);
  `selPermR_cost_le`, `selNumR_cost_le`: their costs;
* `size_legalP_le`, `work_legalP_le` (with `lExtra`): the size and the work of a legalised
  description;
* `SelN`, `SelN.of`: the sizes of the selection circuit (the number `q` of data wires, `k`, the
  width of the program work register, the number of temporaries and the sizes of the root);
* **`selAmpR`**: the generator of the description: the description of the root
  (`rootGenR` with the counted numbering `selNumR`, the root call described by a generator `cG`),
  legalised (`Prg.legalPC`), inside the amplified word (`Amp.ampR`, numbering by the ranks);
* **`selAmpR_val`**: for every `xs`, if `cG` describes the root call (`CallRec.Describes`) and
  `fmR` computes the matrices `rootFm` of Eq. (220), the description expands to the amplified word
  `Amp.cAmp (selX N p xs)` with its wires numbered by their ranks; `selAmpR_val_selS`: the same
  for the selection circuit `RtSel.selS` with any number `q` of data wires;
* `selAmpP`, `selAmpP_val`: the same from a description `cP` of the root call relabelled by
  `gX ∘ place`, with legalisable consumptions.

The size, the work and the cost of the generator are bounded in `Gen/RootCost.lean`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace Root

open Exec Graded.Level Graded.Level.RtSel Graded.Level.Pub Graded.Round Graded.Algo
  Graded.Upper

/-! ### The numbering of the root's wires by the wires of the selection -/

/-- **The rank map of the interface and of the numbering of the temporaries** (`RtSel.ePWS`,
`Algo.eTX`): ranks below `b = 2 + L` (modes and label) and from `b + nW + q` on (temporaries) are
kept; the block of the persistent wires of the program, work wires (`nW`) then data wires (`q`),
is exchanged into data wires then work wires. -/
def selPermR (b nW q r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r b
  if c₁ then pure r else do
    let j ← subC r b
    let c₂ ← ltC j nW
    if c₂ then do
      let s ← addN q j
      addN b s
    else do
      let e ← addN nW q
      let c₃ ← ltC j e
      if c₃ then do
        let s ← subC j nW
        addN b s
      else pure r

section PermVal

variable {b nW q r : ℕ}

/-- Below `b` (the mode wires and the label) the rank map is the identity. -/
lemma selPermR_lo (hr : r < b) : (selPermR b nW q r).val = r := by
  simp [selPermR, hr]

/-- A work wire of the program (block offset `j < nW`) moves behind the `q` data wires. -/
lemma selPermR_wk (h1 : b ≤ r) (h2 : r - b < nW) : (selPermR b nW q r).val = b + (q + (r - b)) := by
  have c1 : ¬ r < b := by omega
  simp [selPermR, c1, h2]

/-- A data wire of the program (block offset `nW ≤ j < nW + q`) moves to the front of the
block. -/
lemma selPermR_dt (h1 : b ≤ r) (h2 : nW ≤ r - b) (h3 : r - b < nW + q) :
    (selPermR b nW q r).val = b + (r - b - nW) := by
  have c1 : ¬ r < b := by omega
  have c2 : ¬ r - b < nW := by omega
  simp [selPermR, c1, c2, h3]

/-- From `b + nW + q` on (the temporaries) the rank map is the identity. -/
lemma selPermR_hi (h1 : b ≤ r) (h3 : nW + q ≤ r - b) : (selPermR b nW q r).val = r := by
  have c1 : ¬ r < b := by omega
  have c2 : ¬ r - b < nW := by omega
  have c3 : ¬ r - b < nW + q := by omega
  simp [selPermR, c1, c2, c3]

end PermVal

/-- **The counted numbering of the root's wires by the ranks of the wires of the amplified word**:
the rank map `selPermR` of the interface, then the layout `Amp.fSelR` of the selection. -/
def selNumR (q nW k r : ℕ) : Cnt ℕ := do
  let L ← addN k 1
  let b ← addN 2 L
  let s ← selPermR b nW q r
  Gen.Amp.fSelR q nW k s

section Numbering

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (k : ℕ)

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- The wires of the root of the selection circuit. -/
local notation "AWq" => AW (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
  (ScRt nq (k + 1))

/-- The wires of the amplified word. -/
local notation "GWq" => Graded.Amp.GW (Fin q) (concWork nq) k (Fintype.card (TWRt nq (k + 1)))

/-- **The numbering of the root's wires by the ranks of the wires of the amplified word**: the
interface `ePWS` with the explicit numberings, the numbering `eTX` of the temporaries, the layout
`Amp.fSel` of the selection, the rank. -/
noncomputable def gX : AWq → ℕ := fun v =>
  ((Rk.rk (Graded.Amp.fSel (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl) (k + 1)) id
    (Sum.map id (eTX nq (k + 1)) v)) : GWq) : Fin (Rk.card GWq)) : ℕ)

/-- **The numbering `gX` is injective.** -/
theorem gX_injective : Function.Injective (gX q hl k) := by
  intro v v' h
  have h1 := Rk.rk_injective (Fin.ext h)
  have h2 := (Graded.Amp.wc_sel (D := Fin q) (w := concWork nq) (k := k)
    (t := Fintype.card (TWRt nq (k + 1)))).inj_f h1
  have h3 := (Sum.map_injective.2 ⟨(ePWS (Fin q) (eDataX _ hl) (ωX hl) (k + 1)).injective,
    Function.injective_id⟩) h2
  exact (Sum.map_injective.2 ⟨Function.injective_id, (eTX nq (k + 1)).injective⟩) h3

end Numbering


section NumVal

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (k : ℕ)

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- The wires of the root of the selection circuit. -/
local notation "AWq" => AW (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
  (ScRt nq (k + 1))

omit hl in
/-- The work wires of the layout are the program work register. -/
lemma card_WWL_eq (hl : 4095 ≤ Fintype.card (Fin q)) : Rk.card (WWL nq) = concWork nq := by
  rw [Rk.card_eq_fintypeCard, concWork, if_pos hl]

omit hl in
/-- The data wires of the layout are `q` wires. -/
lemma card_DWL_eq (hl : 4095 ≤ Fintype.card (Fin q)) : Rk.card (DWL nq) = q := by
  rw [Rk.card_eq_fintypeCard, card_DWL hl, Fintype.card_fin]

/-- **The rank map of the interface and of the numbering of the temporaries.** -/
theorem selPermR_val (v : AWq) :
    (selPermR (2 + (k + 1)) (concWork nq) q (Rk.rk v)).val =
      ((Rk.rk (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl) (k + 1)) id
        (Sum.map id (eTX nq (k + 1)) v)) : Fin (Rk.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
          (Fin q ⊕ Fin (concWork nq)))) ⊕ Fin (Fintype.card (TWRt nq (k + 1)))))) : ℕ) := by
  have hW := card_WWL_eq q hl
  have hD := card_DWL_eq q hl
  have hL : (k + 1) - (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
  rw [eDataX_fin]
  rcases v with (i | i | x | d) | t
  · -- a mode wire
    have e1 : ((Rk.rk (Sum.inl (Sum.inl i) : AWq) : Fin (Rk.card AWq)) : ℕ) = i := rfl
    rw [e1, selPermR_lo (by have := i.isLt; omega)]
    rfl
  · -- a label bit
    have e1 : ((Rk.rk (Sum.inl (Sum.inr (Sum.inl i)) : AWq) : Fin (Rk.card AWq)) : ℕ) =
        2 + i := rfl
    rw [e1, selPermR_lo (by have := i.isLt; omega)]
    rfl
  · -- a work wire of the program
    have e1 : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Sum.inl x))) : AWq) : Fin (Rk.card AWq)) : ℕ) =
        2 + (((k + 1) - (k + 1) / 2 + (k + 1) / 2) + (Rk.rk x : ℕ)) := rfl
    have hx : (Rk.rk x : ℕ) < concWork nq := lt_of_lt_of_eq (Rk.rk x).isLt hW
    rw [e1, selPermR_wk (by omega) (by omega)]
    show _ = 2 + ((k + 1) + (q + (Rk.rk x : ℕ)))
    omega
  · -- a data wire of the program
    have e1 : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr (Sum.inr d))) : AWq) : Fin (Rk.card AWq)) : ℕ) =
        2 + (((k + 1) - (k + 1) / 2 + (k + 1) / 2) + (Rk.card (WWL nq) + (Rk.rk d : ℕ))) := rfl
    have hd : (Rk.rk d : ℕ) < q := lt_of_lt_of_eq (Rk.rk d).isLt hD
    rw [e1, hW, selPermR_dt (by omega) (by omega) (by omega)]
    show _ = 2 + ((k + 1) + (Rk.rk d : ℕ))
    omega
  · -- a temporary
    have e1 : ((Rk.rk (Sum.inr t : AWq) : Fin (Rk.card AWq)) : ℕ) =
        2 + (((k + 1) - (k + 1) / 2 + (k + 1) / 2) + (Rk.card (WWL nq) + Rk.card (DWL nq))) +
          (Rk.rk t : ℕ) := rfl
    rw [e1, hW, hD, selPermR_hi (by omega) (by omega)]
    show _ = 2 + ((k + 1) + (q + concWork nq)) + (Rk.rk t : ℕ)
    omega

/-- **The counted numbering computes `gX`** on the ranks of the root's wires. -/
theorem selNumR_val (v : AWq) : (selNumR q (concWork nq) k (Rk.rk v)).val = gX q hl k v := by
  simp only [selNumR, val_bind, addN_val]
  rw [selPermR_val q hl k v]
  exact Gen.Amp.fSelR_val (D := Fin q) (w := concWork nq) (k := k)
    (t := Fintype.card (TWRt nq (k + 1))) _

/-- **On the temporaries the rank map is the identity**: the numbering `eTX` of the temporaries
by their ranks keeps the rank of every temporary of the root. -/
theorem rk_selPerm_temp (t : TWRt nq (k + 1)) :
    ((Rk.rk (Sum.map (ePWS (Fin q) (eDataX _ hl) (ωX hl) (k + 1)) id
        (Sum.map id (eTX nq (k + 1)) (Sum.inr t : AWq))) : Fin (Rk.card ((Fin 2 ⊕ (Fin (k + 1) ⊕
          (Fin q ⊕ Fin (concWork nq)))) ⊕ Fin (Fintype.card (TWRt nq (k + 1)))))) : ℕ) =
      ((Rk.rk (Sum.inr t : AWq) : Fin (Rk.card AWq)) : ℕ) := by
  have hW := card_WWL_eq q hl
  have hD := card_DWL_eq q hl
  have e1 : ((Rk.rk (Sum.inr t : AWq) : Fin (Rk.card AWq)) : ℕ) =
      2 + (((k + 1) - (k + 1) / 2 + (k + 1) / 2) + (Rk.card (WWL nq) + Rk.card (DWL nq))) +
        (Rk.rk t : ℕ) := rfl
  rw [← selPermR_val q hl k, selPermR_hi (by rw [e1]; omega) (by rw [e1, hW, hD]; omega)]

end NumVal


/-! ### The generator of the description of the returned circuit -/

/-- **The sizes of the selection circuit of the compiler**: the number `q` of data wires, `k`
(label width `k + 1`), the width `nW` of the program work register, the number `t` of
temporaries of the root and the sizes of the root. -/
structure SelN where
  /-- The number of data wires. -/
  q : ℕ
  /-- The label width minus one. -/
  k : ℕ
  /-- The width of the program work register. -/
  nW : ℕ
  /-- The number of temporaries of the root. -/
  t : ℕ
  /-- The sizes of the root. -/
  rt : RtN

/-- The sizes of the selection circuit for `q` data wires and label width `k + 1`. -/
noncomputable def SelN.of (q k : ℕ) : SelN :=
  ⟨q, k, concWork (Fintype.card (Fin q)), Fintype.card (TWRt (Fintype.card (Fin q)) (k + 1)),
    RtN.of (plan (Fintype.card (Fin q))) (Depth.kk (Fintype.card (Fin q)) + 1)
      ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (ScRt (Fintype.card (Fin q)) (k + 1))⟩

@[simp] lemma SelN.of_q (q k : ℕ) : (SelN.of q k).q = q := rfl
@[simp] lemma SelN.of_k (q k : ℕ) : (SelN.of q k).k = k := rfl
@[simp] lemma SelN.of_nW (q k : ℕ) : (SelN.of q k).nW = concWork (Fintype.card (Fin q)) := rfl
@[simp] lemma SelN.of_t (q k : ℕ) :
    (SelN.of q k).t = Fintype.card (TWRt (Fintype.card (Fin q)) (k + 1)) := rfl
@[simp] lemma SelN.of_rt (q k : ℕ) : (SelN.of q k).rt =
    RtN.of (plan (Fintype.card (Fin q))) (Depth.kk (Fintype.card (Fin q)) + 1)
      ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (ScRt (Fintype.card (Fin q)) (k + 1)) := rfl

/-- **The generator of the description of the circuit returned by the compiler** (Theorem 2.2):
the description of the root (`rootGenR`) with its wires numbered by `selNumR`, the root call
described by the generator `cG`; legalised (`Prg.legalPC`); inside the amplified word
(`Amp.ampR`) with the numbering of its wires by their ranks. -/
def selAmpR (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Cnt (Prg LRule ℕ) := do
  let d ← rootGenR S.rt fmR cG (selNumR S.q S.nW S.k)
  let dL ← Prg.legalPC d
  Gen.Amp.ampR S.q S.nW S.k S.t pure dL


/-! ### Size and work of legalised descriptions -/

/-- A legalised gate is at most three gates. -/
lemma length_legal_le (g : Gate ℕ) : g.legal.length ≤ 3 := by
  cases g <;> simp only [Gate.legal] <;> (try split_ifs) <;> simp

lemma length_flatMap_legal_le (l : List (Gate ℕ)) :
    (l.flatMap Gate.legal).length ≤ 3 * l.length := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_legal_le g
    omega

/-- **The size of a legalised description** is at most three times the size of the
description. -/
theorem size_legalP_le : ∀ d : Prg CRule ℕ,
    Prg.size LRule.sem (Prg.legalP d) ≤ 3 * Prg.size CRule.sem d
  | .gates l => by
    simp only [Prg.legalP, Prg.size]
    have := length_flatMap_legal_le l
    omega
  | .feed r o x => by
    simp only [Prg.legalP, Prg.size, LRule.sem, CRule.sem]
    omega
  | .seq a b => by
    simp only [Prg.legalP, Prg.size]
    have := size_legalP_le a
    have := size_legalP_le b
    omega
  | .rep n a => by
    simp only [Prg.legalP, Prg.size]
    have := size_legalP_le a
    omega

/-- The extra cost bound of the legalised corrections of a rule of size `n`
(`LRule.lbound n = CRule.cbound n + lExtra n`). -/
def lExtra (n : ℕ) : ℕ := (2 * (6 * (n * n) + n) + n) * (3 * cB n + 8)

lemma lbound_eq (n : ℕ) : LRule.lbound n = CRule.cbound n + lExtra n := rfl

lemma lExtra_mono {m n : ℕ} (h : m ≤ n) : lExtra m ≤ lExtra n := by
  have := cB_mono h
  unfold lExtra
  gcongr

/-- **The work of the controller on a legalised description** is at most `3 + lExtra S` times
the work on the description, for a description of size at most `S`. -/
theorem work_legalP_le (wc S : ℕ) : ∀ d : Prg CRule ℕ, Prg.size CRule.sem d ≤ S →
    Prg.work LRule.sem wc (Prg.legalP d) ≤ (3 + lExtra S) * Prg.work CRule.sem wc d
  | .gates l, _ => by
    simp only [Prg.legalP, Prg.work]
    have h1 := Nat.mul_le_mul_left wc (length_flatMap_legal_le l)
    have h2 : 3 * (wc * l.length + 1) ≤ (3 + lExtra S) * (wc * l.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : wc * (3 * l.length) = 3 * (wc * l.length) := by ring
    omega
  | .feed r o x, hS => by
    simp only [Prg.size, CRule.sem] at hS
    simp only [Prg.legalP, Prg.work, LRule.sem, CRule.sem, lbound_eq]
    have h1 : lExtra x.size ≤ lExtra S := lExtra_mono (by omega)
    have h2 : lExtra S * 1 ≤ lExtra S * (wc * (3 * r.length) + CRule.cbound x.size + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : (3 + lExtra S) * (wc * (3 * r.length) + CRule.cbound x.size + 1) =
        3 * (wc * (3 * r.length) + CRule.cbound x.size + 1) +
          lExtra S * (wc * (3 * r.length) + CRule.cbound x.size + 1) := by ring
    omega
  | .seq a b, hS => by
    simp only [Prg.size] at hS
    simp only [Prg.legalP, Prg.work]
    have ha := work_legalP_le wc S a (by omega)
    have hb := work_legalP_le wc S b (by omega)
    have e : (3 + lExtra S) * (Prg.work CRule.sem wc a + Prg.work CRule.sem wc b + 1) =
        (3 + lExtra S) * Prg.work CRule.sem wc a + (3 + lExtra S) * Prg.work CRule.sem wc b +
          (3 + lExtra S) := by ring
    omega
  | .rep n a, hS => by
    simp only [Prg.size] at hS
    simp only [Prg.legalP, Prg.work]
    have ha := work_legalP_le wc S a (by omega)
    have h1 := Nat.mul_le_mul_left n (Nat.add_le_add_right ha 1)
    have h2 : n * ((3 + lExtra S) * Prg.work CRule.sem wc a + 1) ≤
        (3 + lExtra S) * (n * (Prg.work CRule.sem wc a + 1)) := by
      have : n ≤ (3 + lExtra S) * n := Nat.le_mul_of_pos_left n (by omega)
      nlinarith
    have e : (3 + lExtra S) * (n * (Prg.work CRule.sem wc a + 1) + 1) =
        (3 + lExtra S) * (n * (Prg.work CRule.sem wc a + 1)) + (3 + lExtra S) := by ring
    omega

/-! ### Costs of the numbering -/

/-- The rank map keeps the ranks of the selection below `b + nW + q + t`. -/
lemma selPermR_lt {b nW q t r : ℕ} (hr : r < b + (nW + q) + t) :
    (selPermR b nW q r).val < b + (q + nW) + t := by
  by_cases b1 : r < b
  · rw [selPermR_lo b1]; omega
  · by_cases b2 : r - b < nW
    · rw [selPermR_wk (by omega) b2]; omega
    · by_cases b3 : r - b < nW + q
      · rw [selPermR_dt (by omega) (by omega) b3]; omega
      · rw [selPermR_hi (by omega) (by omega)]; omega

/-- The cost of the rank map of the interface: at most `7 cB Z`. -/
theorem selPermR_cost_le {Z b nW q r : ℕ} (hr : r < 2 ^ Z) (hb : b < 2 ^ Z)
    (he : nW + q < 2 ^ Z) : (selPermR b nW q r).cost ≤ 7 * cB Z := by
  have hj : r - b < 2 ^ Z := by omega
  have hW : nW < 2 ^ Z := by omega
  have hq : q < 2 ^ Z := by omega
  have c1 := cN_le_cB hr hb
  have c2 := cN_le_cB hj hW
  have c3 := cN_le_cB hq hj
  have c5 := cN_le_cB hW hq
  have c6 := cN_le_cB hj he
  unfold selPermR
  by_cases b1 : r < b
  · simp [b1]; omega
  · by_cases b2 : r - b < nW
    · have c4 := cN_le_cB hb (show q + (r - b) < 2 ^ Z by omega)
      simp [b1, b2]; omega
    · by_cases b3 : r - b < nW + q
      · have c7 := cN_le_cB hb (show r - b - nW < 2 ^ Z by omega)
        simp [b1, b2, b3]; omega
      · simp [b1, b2, b3]; omega

/-- **The cost of the counted numbering** on a rank of the root's wires: at most `27 cB Z`. -/
theorem selNumR_cost_le {Z q nW k t r : ℕ} (hr : r < 2 + ((k + 1) + (nW + q)) + t)
    (hZ : q + 2 * nW + 3 * k + t + 16 < 2 ^ Z) : (selNumR q nW k r).cost ≤ 27 * cB Z := by
  have c1 := cN_le_cB (show k < 2 ^ Z by omega) (show 1 < 2 ^ Z by omega)
  have c2 := cN_le_cB (show 2 < 2 ^ Z by omega) (show k + 1 < 2 ^ Z by omega)
  have c3 := selPermR_cost_le (b := 2 + (k + 1)) (nW := nW) (q := q) (show r < 2 ^ Z by omega)
    (by omega) (by omega)
  have hs := selPermR_lt (b := 2 + (k + 1)) (nW := nW) (q := q) (t := t) (r := r) (by omega)
  have c4 := Gen.Amp.fSelR_cost_le (Z := Z) q nW k t (selPermR (2 + (k + 1)) nW q r).val
    (by omega) (by omega)
  simp only [selNumR, cost_bind, addN_cost, addN_val]
  omega

/-- **The generator of the description from a description `cP` of the root call** (on the
numbering of the root call's wires through `selNumR`): the description of the root
(`rootPrgR`), legalised, inside the amplified word. -/
def selAmpP (S : SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cP : Prg CRule ℕ) :
    Cnt (Prg LRule ℕ) := do
  let d ← rootPrgR S.rt (selNumR S.q S.nW S.k) fmR cP
  let dL ← Prg.legalPC d
  Gen.Amp.ampR S.q S.nW S.k S.t pure dL

section Main

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (k : ℕ)

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- The wires of the amplified word. -/
local notation "GWq" => Graded.Amp.GW (Fin q) (concWork nq) k (Fintype.card (TWRt nq (k + 1)))

/-- **The matrices of the root phase states** (Eq. (220)) of the selection of the programs
`xs`. -/
noncomputable abbrev rootFmX (xs : Bits (Fin (k + 1)) → FDesc (walshFam nq) (Depth.kk nq + 1)) :
    Bits (Fin ((k + 1) - (k + 1) / 2)) → Bits (Fin ((k + 1) / 2)) →
      Matrix (Fin ((plan nq).wid (Depth.kk nq + 1))) (Fin ((plan nq).wid (Depth.kk nq + 1)))
        (ZMod 2) :=
  rootFm (plan nq) hl (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (rootDesc (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (labRt (k + 1) xs))

/-- **The description of the amplified word of the selection circuit** `selS` with the explicit
interface: if `cG` describes the root call of the programs `xs` and `fmR` computes the matrices
of the root phase states, the description expands to the amplified word with its wires numbered
by their ranks. -/
theorem selAmpR_val_selS (xs : Bits (Fin (k + 1)) → FDesc (walshFam nq) (Depth.kk nq + 1))
    (S : SelN) (hS : S = SelN.of q k) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((k + 1) - (k + 1) / 2))) (b : Bits (Fin ((k + 1) / 2)))
      (i j : Fin ((plan nq).wid (Depth.kk nq + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val = decide (rootFmX q hl k xs a b i j = 1))
    (cG : CallRec.NGen) (hcG : CallRec.Describes cG (rootCall hl (k + 1) xs)) :
    Prg.circ LRule.sem (selAmpR S fmR cG).val =
      (Graded.Amp.cAmp (selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1)))).map
        fun v : GWq => ((Rk.rk v : Fin (Rk.card GWq)) : ℕ) := by
  subst hS
  obtain ⟨h1, h2⟩ := describes_rootGenR (plan nq) hl (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
    ((k + 1) / 2) (ScRt nq (k + 1))
    (rootDesc (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (labRt (k + 1) xs))
    (rootCall hl (k + 1) xs) cG hcG fmR hfm (gX q hl k) (gX_injective q hl k)
    (selNumR q (concWork nq) k) (selNumR_val q hl k)
  have h3 := (congrArg (Prg.circ LRule.sem) (Prg.legalPC_val _)).trans
    ((Prg.circ_legalP _ h2).trans
      ((congrArg Circ.legal h1).trans (Circ.legal_map (gX_injective q hl k) _)))
  have h4 : ((selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1))).map
      Graded.Amp.fSel).map (fun v : GWq => ((Rk.rk v : Fin (Rk.card GWq)) : ℕ)) =
      (Circ.legal (rootCirc (plan nq) hl (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
        (ScRt nq (k + 1)) (rootDesc (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
          ((k + 1) / 2) (labRt (k + 1) xs)) (rootCall hl (k + 1) xs))).map (gX q hl k) := by
    unfold selS rootSelE
    rw [Circ.map_map, Circ.map_map, Circ.map_map]
    congr 1
  simp only [selAmpR, val_bind, SelN.of_q, SelN.of_k, SelN.of_nW, SelN.of_t, SelN.of_rt]
  exact Gen.Amp.ampR_val_rk (D := Fin q) (w := concWork nq) (k := k)
    (t := Fintype.card (TWRt nq (k + 1))) LRule.sem
    (selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1))) _ (h3.trans h4.symm)

/-- **The description of the amplified word from a description of the root call**: if `cP`
describes the root call of the programs `xs` relabelled by `gX ∘ place`, with legalisable
consumptions, and `fmR` computes the matrices of the root phase states, the description expands
to the amplified word of the selection circuit with its wires numbered by their ranks. -/
theorem selAmpP_val_selS (xs : Bits (Fin (k + 1)) → FDesc (walshFam nq) (Depth.kk nq + 1))
    (S : SelN) (hS : S = SelN.of q k) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((k + 1) - (k + 1) / 2))) (b : Bits (Fin ((k + 1) / 2)))
      (i j : Fin ((plan nq).wid (Depth.kk nq + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val = decide (rootFmX q hl k xs a b i j = 1))
    (cP : Prg CRule ℕ)
    (hcP : Prg.circ CRule.sem cP = (rootCall hl (k + 1) xs).map (gX q hl k ∘
      place (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (ScRt nq (k + 1))))
    (hok : Prg.FeedOK cP) :
    Prg.circ LRule.sem (selAmpP S fmR cP).val =
      (Graded.Amp.cAmp (selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1)))).map
        fun v : GWq => ((Rk.rk v : Fin (Rk.card GWq)) : ℕ) := by
  subst hS
  have h1 := rootPrgR_val (plan nq) hl (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
    (ScRt nq (k + 1))
    (rootDesc (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2) (labRt (k + 1) xs))
    (rootCall hl (k + 1) xs) (gX q hl k) (selNumR q (concWork nq) k) (selNumR_val q hl k) fmR hfm
    cP hcP
  have h2 := rootPrgR_feedOK (SelN.of q k).rt (selNumR q (concWork nq) k) fmR cP hok
  have h3 := (congrArg (Prg.circ LRule.sem) (Prg.legalPC_val _)).trans
    ((Prg.circ_legalP _ h2).trans
      ((congrArg Circ.legal h1).trans (Circ.legal_map (gX_injective q hl k) _)))
  have h4 : ((selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1))).map
      Graded.Amp.fSel).map (fun v : GWq => ((Rk.rk v : Fin (Rk.card GWq)) : ℕ)) =
      (Circ.legal (rootCirc (plan nq) hl (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2) ((k + 1) / 2)
        (ScRt nq (k + 1)) (rootDesc (plan nq) (Depth.kk nq + 1) ((k + 1) - (k + 1) / 2)
          ((k + 1) / 2) (labRt (k + 1) xs)) (rootCall hl (k + 1) xs))).map (gX q hl k) := by
    unfold selS rootSelE
    rw [Circ.map_map, Circ.map_map, Circ.map_map]
    congr 1
  simp only [selAmpP, val_bind, SelN.of_q, SelN.of_k, SelN.of_nW, SelN.of_t, SelN.of_rt]
  exact Gen.Amp.ampR_val_rk (D := Fin q) (w := concWork nq) (k := k)
    (t := Fintype.card (TWRt nq (k + 1))) LRule.sem
    (selS (Fin q) hl (eDataX _ hl) (ωX hl) (k + 1) xs (eTX nq (k + 1))) _ (h3.trans h4.symm)

end Main


/-- **The description of the circuit returned by the compiler** (Theorem 2.2): for program
descriptions `xs`, a generator `cG` describing the root call of the programs `xs (progIdx y)`
(`CallRec.Describes`) and a family `fmR` computing the matrices of the root phase states, the
description `selAmpR` expands to the amplified word `Amp.cAmp (selX N p xs)` of Lemma 9.2 with its
wires numbered by their ranks. -/
theorem selAmpR_val (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) (S : SelN)
    (hS : S = SelN.of (qOf N) (kOf p)) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((kOf p + 1) - (kOf p + 1) / 2))) (b : Bits (Fin ((kOf p + 1) / 2)))
      (i j : Fin ((plan (Fintype.card (Fin (qOf N)))).wid
        (Depth.kk (Fintype.card (Fin (qOf N))) + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val =
        decide (rootFmX (qOf N) (hlN N) (kOf p) (fun y => xs (Block.progIdx y)) a b i j = 1))
    (cG : CallRec.NGen)
    (hcG : CallRec.Describes cG (rootCall (hlN N) (kOf p + 1) (fun y => xs (Block.progIdx y)))) :
    Prg.circ LRule.sem (selAmpR S fmR cG).val =
      (Graded.Amp.cAmp (selX N p xs)).map fun v => (Rk.rk v : ℕ) :=
  selAmpR_val_selS (qOf N) (hlN N) (kOf p) (fun y => xs (Block.progIdx y)) S hS fmR hfm cG hcG



/-- **The description of the circuit returned by the compiler from a description of the root
call** (Theorem 2.2): for program descriptions `xs` and a description `cP` of the root call of
the programs `xs (progIdx y)` relabelled by `gX ∘ place`, with legalisable consumptions, the
description `selAmpP` expands to `Amp.cAmp (selX N p xs)` with its wires numbered by their
ranks. -/
theorem selAmpP_val (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) (S : SelN)
    (hS : S = SelN.of (qOf N) (kOf p)) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((kOf p + 1) - (kOf p + 1) / 2))) (b : Bits (Fin ((kOf p + 1) / 2)))
      (i j : Fin ((plan (Fintype.card (Fin (qOf N)))).wid
        (Depth.kk (Fintype.card (Fin (qOf N))) + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val =
        decide (rootFmX (qOf N) (hlN N) (kOf p) (fun y => xs (Block.progIdx y)) a b i j = 1))
    (cP : Prg CRule ℕ)
    (hcP : Prg.circ CRule.sem cP =
      (rootCall (hlN N) (kOf p + 1) (fun y => xs (Block.progIdx y))).map
        (gX (qOf N) (hlN N) (kOf p) ∘ place (plan (Fintype.card (Fin (qOf N))))
          (Depth.kk (Fintype.card (Fin (qOf N))) + 1) ((kOf p + 1) - (kOf p + 1) / 2)
          ((kOf p + 1) / 2) (ScRt (Fintype.card (Fin (qOf N))) (kOf p + 1))))
    (hok : Prg.FeedOK cP) :
    Prg.circ LRule.sem (selAmpP S fmR cP).val =
      (Graded.Amp.cAmp (selX N p xs)).map fun v => (Rk.rk v : ℕ) :=
  selAmpP_val_selS (qOf N) (hlN N) (kOf p) (fun y => xs (Block.progIdx y)) S hS fmR hfm cP hcP hok

end Root

end Gen

end Graded
