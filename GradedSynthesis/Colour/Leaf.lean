import GradedSynthesis.Colour.Counts

/-!
# One compact colour of the last internal level at the layout `l`

The leaf lookup of a colour reads the compact address `p, r_intra` (`n = h + 2j` bits), split by
`Colour.eA` into `n - a` high and `a = ⌊(n - 2β - 4)/2⌋` low bits.

* `Colour.tableC t kids`: the compact table of colour `t` of a logical child family `kids`: at
  the compact address `(p, v)` the entry of `(p, nbr t p v)`. Pulled back to the pair `(p, r)` it
  is `kids p (nbr t p r_intra)` (`Colour.tableC_pull`), which is `kids p r` on the pairs of colour
  `t` (`Colour.tableC_active`); off that colour the piece selects the identity, so the colour
  operation of the table is that of the logical family (`Colour.colT_tableC`).
* `Colour.wd_sq_le`, `Colour.colour_width`: with `K = 21·4^β` and `2β + 4 ≤ n`, the lookup width
  `w = max(2^{n-a}, 2^a K)` satisfies `w² ≤ 2·2^n K`, hence `6·2^h·w² ≤ 252·(2^{h+j}·2^β)²`.
* `Colour.colour_weights`: the records of the three calls are `teleWeights (6w)`.

At the layout `l` (`4095 ≤ l`) the calls use the interpreter `Micro.decP7` and indicator-loaded
corrections, and their leaf operators are the height-zero decodings `Round.decU hl 0 x`.

* `Round.colourL`: the elementary circuit of one colour for a compact table.
* `Round.colourL_records`: placed by any injective map among other wires, it consumes the six
  placed pending states and applies the placed colour operation of the table, with the records
  `teleWeights (6w)`; the other wires are arbitrary and untouched.
* `Round.colourL_records_kids`: for the compact table of a logical child family, the colour
  operation is that of the logical family itself, for every family of leaf strings.
* `Round.colourL_counts`: elementary, Toffoli and operation counts and the number of wires.
* `Round.colourL_width`: at the terminal layout (`h = hcL l 0`, `j = jcL l 0`, so `n = MkExp l`)
  the width actually used satisfies `6 s w² ≤ 252 (D b)²` with `s = 2^h`, `D = 2^{h+j}`,
  `b = 2^{bexp l}`; `Round.colourL_width_ff` states it with `ff (uu l (kk l))`, `uu l (kk l)`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog Node Logical SelLeaf

/-! ### The compact table and the logical child family -/

section Table

variable {h j β : ℕ} {A : Type*}

/-- **The compact table of colour `t`** of a logical child family: at the compact address with
high part `i` and low part `k`, i.e. `(p, v) = adrMk (eA h j β) i k`, the entry of the pair
`(p, nbr t p v)`. -/
noncomputable def tableC (t : Fin h → Bool) (kids : Bits (FW h j) → Bits (FW h j) → A)
    (i : Bits (Fin (hiA h j β))) (k : Bits (Fin (loA h j β))) : A :=
  kids (LeafCall.adrMk (eA h j β) i k ∘ Sum.inl)
    (nbr t (LeafCall.adrMk (eA h j β) i k ∘ Sum.inl) (LeafCall.adrMk (eA h j β) i k ∘ Sum.inr))

/-- The compact table pulled back to the pair `(p, r)`. -/
lemma tableC_pull (t : Fin h → Bool) (kids : Bits (FW h j) → Bits (FW h j) → A)
    (p r : Bits (FW h j)) :
    tableC (β := β) t kids (LeafCall.adrHi (eA h j β) (addrC p r))
        (LeafCall.adrLo (eA h j β) (addrC p r)) = kids p (nbr t p (r ∘ Sum.inr)) := by
  unfold tableC
  rw [LeafCall.adrMk_hi_lo]
  rfl

/-- On the pairs of colour `t` the compact table reads the logical family. -/
lemma tableC_active (t : Fin h → Bool) (kids : Bits (FW h j) → Bits (FW h j) → A)
    (p r : Bits (FW h j)) (hc : colOf p r = t) :
    tableC (β := β) t kids (LeafCall.adrHi (eA h j β) (addrC p r))
        (LeafCall.adrLo (eA h j β) (addrC p r)) = kids p r := by
  rw [tableC_pull, ← (eq_nbr_iff t p r (r ∘ Sum.inr)).2 ⟨hc, rfl⟩]

variable {CW CD : Type} [Fintype CW] [Fintype CD] [DecidableEq CW] [DecidableEq CD]

/-- **A piece depends only on the family at the pairs of its colour.** -/
lemma pieceW4_congr (U V : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (t : Fin h → Bool)
    (σ : Fin 4) (hUV : ∀ p r, colOf p r = t → U p r = V p r) :
    pieceW4 U t σ = pieceW4 V t σ := by
  have he : Wsel U t = Wsel V t := by
    funext x
    unfold Wsel
    by_cases hc : colOf (lp x) (lr x) = t
    · rw [if_pos hc, if_pos hc, hUV _ _ hc]
    · rw [if_neg hc, if_neg hc]
  unfold pieceW4 QT selT selL
  rw [he]

end Table

section ColT

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **The colour operation depends only on the family at the pairs of its colour.** -/
lemma colT_congr (Uf Vf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) (hUV : ∀ lb p r, colOf p r = t → Uf lb p r = Vf lb p r) :
    colT bexp m K L h j C Uf t = colT bexp m K L h j C Vf t := by
  have hfun : ∀ c : Bits (Fin L ⊕ (Fin 4 ⊕ Fin 2)),
      pieceW4 (Uf (c ∘ Sum.inl)) t (σOf (c ∘ Sum.inr ∘ Sum.inl)) =
        pieceW4 (Vf (c ∘ Sum.inl)) t (σOf (c ∘ Sum.inr ∘ Sum.inl)) :=
    fun c => pieceW4_congr _ _ t _ (hUV (c ∘ Sum.inl))
  unfold colT
  simp only [hfun]

/-- **The colour operation of the compact table is that of the logical family.** -/
lemma colT_tableC (t : Fin h → Bool)
    (kids : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) :
    colT bexp m K L h j C (famU bexp m K L h j (fun lb => tableC t (kids lb)) V) t =
      colT bexp m K L h j C (fun lb p r => V (kids lb p r)) t :=
  colT_congr _ _ t fun lb p r hc => by
    simp only [famU]
    rw [tableC_active (β := bexp) t (kids lb) p r hc]

end ColT

/-! ### The width of the compact lookup -/

/-- **The width bound of the compact split**: with `K = 21·(2^β)²` and `2β + 4 ≤ n = h + 2j`,
`w = max(2^{n-a}, 2^a K)` satisfies `w² ≤ 2·2^n·K`. -/
theorem wd_sq_le (h j β : ℕ) (hn : 2 * β + 4 ≤ h + 2 * j) :
    (LeafCall.wd (hiA h j β) (loA h j β) (21 * (2 ^ β) ^ 2)) ^ 2 ≤
      2 * 2 ^ (h + 2 * j) * (21 * (2 ^ β) ^ 2) := by
  set r := h + 2 * j with hrdef
  set a := loA h j β with ha
  have ha' : a = (r - 2 * β - 4) / 2 := by rw [ha, loA]
  set n := r - 2 * β - 2 * a with hndef
  have hn45 : n = 4 ∨ n = 5 := by omega
  have hr' : r = 2 * β + 2 * a + n := by omega
  have hh : hiA h j β = 2 * β + a + n := by
    have hsum := hiA_add_loA h j β
    omega
  set v := 2 ^ (2 * β + a) with hv
  have hβ : (2 : ℕ) ^ (2 * β) = (2 ^ β) ^ 2 := by rw [mul_comm 2 β, pow_mul]
  have hi : 2 ^ hiA h j β = v * 2 ^ n := by rw [hh, pow_add (2 : ℕ) (2 * β + a)]
  have lo : 2 ^ a * (21 * (2 ^ β) ^ 2) = 21 * v := by
    rw [hv, pow_add, hβ]
    ring
  have rhs : 2 * 2 ^ r * (21 * (2 ^ β) ^ 2) = (42 * 2 ^ n) * v ^ 2 := by
    have hpow : (2 : ℕ) ^ r = 2 ^ (2 * β) * (2 ^ a) ^ 2 * 2 ^ n := by
      rw [hr', pow_add, pow_add, mul_comm 2 a, pow_mul (2 : ℕ) a]
    rw [hpow, hv, pow_add (2 : ℕ) (2 * β) a, hβ]
    ring
  unfold LeafCall.wd
  rw [rhs, hi, lo]
  have hm : max (v * 2 ^ n) (21 * v) = max (2 ^ n) 21 * v := by
    rcases hn45 with h4 | h5
    · rw [h4]; norm_num; omega
    · rw [h5]; norm_num; omega
  rw [hm, mul_pow]
  apply Nat.mul_le_mul_right
  rcases hn45 with h4 | h5 <;> [rw [h4]; rw [h5]] <;> norm_num

/-- **The coefficient estimate of a compact colour**: `6·2^h·w² ≤ 252·(2^{h+j}·2^β)²`, i.e.
`6 s w² ≤ 252 (D b)²` for the width actually used. -/
theorem colour_width (h j β : ℕ) (hn : 2 * β + 4 ≤ h + 2 * j) :
    6 * 2 ^ h * (LeafCall.wd (hiA h j β) (loA h j β) (21 * (2 ^ β) ^ 2)) ^ 2 ≤
      252 * (2 ^ (h + j) * 2 ^ β) ^ 2 := by
  refine (Nat.mul_le_mul_left _ (wd_sq_le h j β hn)).trans (le_of_eq ?_)
  have e1 : (2 : ℕ) ^ (h + 2 * j) = 2 ^ h * (2 ^ j) ^ 2 := by
    rw [pow_add, mul_comm 2 j, pow_mul]
  rw [e1, pow_add]
  ring

/-- **The records of the three calls of a colour**: `colW (w + w) = teleWeights (6w)`. -/
lemma colour_weights (w : ℕ) : colW (w + w) = teleWeights (6 * w) := by
  have hzero : teleWeights 0 = [1] := by simp [teleWeights, allBits]
  unfold colW
  rw [← hzero, teleWeights_seq, teleWeights_seq, teleWeights_seq]
  congr 1
  omega

end Colour

namespace Round

open Prog Logical Sec5 Depth Precision Colour SelLeaf LeafCall

variable {l L h j : ℕ}

/-- The wires of one colour at the layout `l` (indicator workspace `Bits (Fin L) ⊕ Unit`). -/
abbrev CWl (l L h j : ℕ) : Type :=
  CWr (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j (gridExp l))

/-- **The elementary circuit of one colour at the layout `l`** for a compact table `f` (high and
low parts of the compact address) and the colour `t`. -/
noncomputable def colourL (l L h j : ℕ) (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l))) :
    Circ (CWl l L h j) :=
  colourE (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
    (Micro.decP7 (bexp l) (gridExp l) (KL l)) t (corrInd f false) (corrInd f true)

/-- The Toffoli gates of the leaf circuit at the layout `l` (`Micro.counts_leafCircB`). -/
noncomputable def leafT (l : ℕ) : ℕ :=
  50 + 2 * gridExp l + 16 * (2 + (17 + 7 * gridExp l + 8 * bexp l) * KL l) + 48 * bexp l

/-- **One colour at the layout `l` consumes its six pending states.** Placed by any injective
`φ` among other wires (other colours' pending states, spectators), the elementary colour circuit
applies the placed colour operation `colT` of the leaf family `famU f (decU hl 0)` to every input
whose rows are admissible on the placed wires, with the records `teleWeights (6w)` of three
selected calls, for every compact table `f` of leaf strings. -/
theorem colourL_records (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : CWl l L h j → κ} (hφ : Function.Injective φ)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmC (GoodInd labW eInd tInd) (z ∘ φ)) :
    RecordsAre ((colourL l L h j t f).map φ)
      (liftOp φ (sixP (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit) f) * E)
      (liftOp φ (colT (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        (famU (bexp l) (gridExp l) (KL l) L h j f fun x => decU (F := F) hl 0 x) t) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (6 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  have hr := records_colour_map (P := Micro.decP7 (bexp l) (gridExp l) (KL l))
    (Micro.decPB_eval 7 _ _ _) t f (feedCorr_valid (port_ne_tInd false) eInd_ne_tInd)
    (feedCorr_valid (port_ne_tInd true) eInd_ne_tInd) readsLC_goodInd hφ E hE
  rw [colour_weights] at hr
  unfold RecordsAre at hr ⊢
  rw [colourL, Circ.recs_map hφ, recs_colourE, ← Circ.recs_map hφ]
  exact hr

/-- **One colour with its compact table, for the logical child family.** For every family
`kids` of leaf strings indexed by the label and the pair `(p, r)`, the colour circuit with the
compact table of colour `t` (`tableC`) applies the colour operation of the logical family
`(lb, p, r) ↦ decU hl 0 (kids lb p r)` itself, with the records `teleWeights (6w)`. -/
theorem colourL_records_kids (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin h → Bool)
    (kids : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : CWl l L h j → κ} (hφ : Function.Injective φ)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → AdmC (GoodInd labW eInd tInd) (z ∘ φ)) :
    RecordsAre ((colourL l L h j t fun lb => tableC t (kids lb)).map φ)
      (liftOp φ (sixP (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        fun lb => tableC t (kids lb)) * E)
      (liftOp φ (colT (bexp l) (gridExp l) (KL l) L h j (Bits (Fin L) ⊕ Unit)
        (fun lb p r => decU (F := F) hl 0 (kids lb p r)) t) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (6 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  have hr := colourL_records F hl t (fun lb => tableC t (kids lb)) hφ E hE
  rwa [colT_tableC] at hr

/-- **Resources of one colour at the layout `l`**: elementary; Toffoli gates at most the three
calls' two lookups (`6w` each) and leaf circuits, and the `gatesC` gates around them; operations
at most three times the lookups' `18w + B` each, the leaf circuits' and three times the gates
around them; and the number of wires (`2^a` low indicators). -/
theorem colourL_counts (t : Fin h → Bool)
    (f : Bits (Fin L) → Bits (Fin (hiA h j (bexp l))) → Bits (Fin (loA h j (bexp l))) →
      Bits (Fin (KL l))) :
    (colourL l L h j t f).Elem ∧
      (colourL l L h j t f).tofCount ≤
        3 * (12 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + leafT l) +
          gatesC h j (nW h j (gridExp l)) ∧
      (colourL l L h j t f).opCount ≤
        3 * (6 * (18 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) * (2 * 2 ^ L + 1)) +
          3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l)) ∧
      Fintype.card (CWl l L h j) =
        L + 2 * nW h j (gridExp l) + 3 * h + j + bexp l + KL l +
          Micro.tL (bexp l) (gridExp l) (KL l) + (2 ^ L + 1) +
          14 * wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 2 ^ loA h j (bexp l) + 40 := by
  have hT : ∀ b s, ((corrInd (bexp := bexp l) (m := gridExp l) (ah := hiA h j (bexp l))
      (al := loA h j (bexp l)) (K := KL l) f b s).map Gate.tof).sum ≤ 0 := by
    intro b s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s g hg
  have hB : ∀ b s, (corrInd (bexp := bexp l) (m := gridExp l) (ah := hiA h j (bexp l))
      (al := loA h j (bexp l)) (K := KL l) f b s).length ≤
      (wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) * (2 * 2 ^ L + 1) :=
    fun b s => length_feedCorr_le (W b).port (XorLk.Wires.lkQ f) s
  obtain ⟨e, tc, oc⟩ := counts_colourE (P := Micro.decP7 (bexp l) (gridExp l) (KL l))
    (one_le_KL l) t (corrInd f false) (corrInd f true) 0 _ (hT false) (hT true) (hB false)
    (hB true) (noT_corrInd f false) (noT_corrInd f true)
  have hc := Micro.counts_leafCircB (bexp l) (gridExp l) (KL l)
  have h1 : (Micro.leafCirc (Micro.decP7 (bexp l) (gridExp l) (KL l))).tofCount ≤ leafT l := hc.1
  have h2 : (Micro.leafCirc (Micro.decP7 (bexp l) (gridExp l) (KL l))).opCount ≤ 3 * leafT l :=
    hc.2.1
  refine ⟨e, ?_, ?_, ?_⟩
  · refine tc.trans ?_
    omega
  · refine oc.trans ?_
    omega
  · rw [card_CWr]
    simp [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]

/-- The compact address at the terminal layout has `MkExp l` bits. -/
lemma terminal_exp (hl : 4095 ≤ l) : hcL l 0 + 2 * jcL l 0 = MkExp l := by
  have h := hc_add_jc hl 0
  have hf := ff_le_uu hl 0
  simp only [hcL, cbS, jcL, Nat.sub_zero] at h hf ⊢
  unfold MkExp
  omega

/-- **The terminal coefficient estimate for the width actually used**: at the terminal layout
(`h = hcL l 0` group bits, `j = jcL l 0` intra-group bits), the compact lookup of a colour has
`6 s w² ≤ 252 (D b)²` with `s = 2^h`, `D = 2^{h+j}`, `b = 2^{bexp l}`. -/
theorem colourL_width (hl : 4095 ≤ l) :
    6 * 2 ^ hcL l 0 *
        (wd (hiA (hcL l 0) (jcL l 0) (bexp l)) (loA (hcL l 0) (jcL l 0) (bexp l)) (KL l)) ^ 2 ≤
      252 * (2 ^ (hcL l 0 + jcL l 0) * 2 ^ bexp l) ^ 2 := by
  have hmin : 2 * bexp l + 4 ≤ hcL l 0 + 2 * jcL l 0 := by
    rw [terminal_exp hl]
    have h := Dk_le_Mk hl
    rw [uu_kk_eq] at h
    have hB := bexp_small hl
    have hL := LL_le l
    omega
  exact colour_width _ _ _ hmin

/-- The terminal coefficient estimate in the form of `Round.terminal_bits`:
`6·2^{f(u)}·w² ≤ 252·(2^u·2^{bexp l})²` with `u = uu l (kk l)`, for the split actually used
(`a = loA`, `MkExp l - a = hiA`). -/
theorem colourL_width_ff (hl : 4095 ≤ l) :
    6 * 2 ^ ff (uu l (kk l)) *
        (wd (hiA (hcL l 0) (jcL l 0) (bexp l)) (loA (hcL l 0) (jcL l 0) (bexp l)) (KL l)) ^ 2 ≤
      252 * (2 ^ uu l (kk l) * 2 ^ bexp l) ^ 2 := by
  have h1 : hcL l 0 = ff (uu l (kk l)) := by simp [hcL, cbS]
  have h2 : hcL l 0 + jcL l 0 = uu l (kk l) := by
    have := hc_add_jc hl 0
    simpa using this
  have := colourL_width hl
  rwa [h2, h1] at this

end Round

end Graded
