import GradedSynthesis.Gen.LvlLay
import GradedSynthesis.Gen.WalWord
import GradedSynthesis.Gen.BasicCode
import GradedSynthesis.Level.Psi

/-!
# Counted word circuits, supply decoders and the time slots of the recursion (Sections 6–7)

Generators on wire numbers (`Gen/Reg.lean`) for

* `Level.WordLay.plR`, `wordGR`: the placement `WordLay.pl` of the wires of the word circuit of
  Lemma 5.2 (`Walsh.WG.Ww = Pw ⊕ Sw`) on its ranks, from counted families of the mode wires,
  the seed register, the data and the scratch, and the word circuit `WordLay.wordG` (the loader
  `ld`, the copy of the enable into a mode wire, the coherent circuit of the word
  `Walsh.WG.fullW` through `Gen.Walsh.WG.fullWSR`, the copy and the loader again);
* `Level.USup.ULay.decR`: the decoders `ULay.dec` of the binary group and entry registers of the
  compact packed supply into the group and entry indicators, through counted encodings;
* `Level.USup.bankLocR`, `bkR`: the position `bankLoc` of a wire of the packed bank (its rank in
  the supply's registers and the bank's scratch) and the placement `ULay.bk` of the bank, at the
  number `pkbNum x` of the wire `x` (the constructors in order, row-major), from the counted
  numberings of the supply's registers and of the scratch;
* `Level.nbOfR`, `HnR`, `csLR`, `slotOfR`, `bunOfR`, `colFR`, `colFBitR`: the counted numbers of
  phase states per call `nbOf`, of triples `Hn`, the ranks of the colours `csL` in the order of
  the time slots, the slot and bundle position of a triple, and the colour `colF` of a time slot
  (its rank is the slot, its bits are the binary digits of the slot). The number of group bits
  `hcL l h` of the schedule is an input `hc` of these functions.
-/

namespace Graded

namespace Gen

open Exec

/-! ### The word circuit -/

namespace Level

namespace WordLay

open Graded.Walsh.WG (Ww Pw Sw rW)

section Word

variable {ι : Type} {u β t : ℕ}

/-- **The counted placement of the word's wires** (`WordLay.pl`) on the ranks of
`Ww u β t = Pw ⊕ Sw`: the mode wires (ranks `0, 1`), the seed (`2 + k`), the data
(`2 + rW + rk d`) and the scratch (`|Pw| + rk s`). -/
def plR (u β t : ℕ) (μR sdR datR scR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let cP ← Walsh.WG.cardPR u β t
  let c ← ltC r cP
  if c then do
    let c₂ ← ltC r 2
    if c₂ then μR r else do
      let r₁ ← subC r 2
      let rw ← Walsh.WG.rWR u β t
      let c₃ ← ltC r₁ rw
      if c₃ then sdR r₁ else do
        let r₂ ← subC r₁ rw
        datR r₂
  else do
    let r₁ ← subC r cP
    scR r₁

theorem plR_val (f : ι → ℕ) (L : Graded.Level.WordLay ι u β t) (μR sdR datR scR : ℕ → Cnt ℕ)
    (hμ : ∀ k : Fin 2, (μR k).val = f (L.μ k))
    (hsd : ∀ k : Fin (rW u β t), (sdR k).val = f (L.sd k))
    (hdat : ∀ v : Fin u ⊕ Fin β, (datR (Rk.rk v)).val = f (L.dat v))
    (hsc : ∀ v : Sw u β t, (scR (Rk.rk v)).val = f (L.sc v)) (v : Ww u β t) :
    (plR u β t μR sdR datR scR (Rk.rk v)).val = f (L.pl v) := by
  have hcP := Walsh.WG.cardPR_val u β t
  have hrw := Walsh.WG.rWR_val u β t
  rcases v with (k | (k | d)) | s
  · have e : ((Rk.rk (Sum.inl (Sum.inl k) : Ww u β t) : Fin _) : ℕ) = k := rfl
    have h1 : (k : ℕ) < Rk.card (Pw u β t) := by
      have := Walsh.WG.card_Pw u β t; omega
    simp only [plR, e, val_bind, hcP, ltC_val, h1, decide_true, if_true, k.isLt, hμ]
    rfl
  · have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inl k)) : Ww u β t) : Fin _) : ℕ) = 2 + k := rfl
    have h1 : 2 + (k : ℕ) < Rk.card (Pw u β t) := by
      have := Walsh.WG.card_Pw u β t; have := k.isLt; omega
    have h2 : ¬ (2 + (k : ℕ) < 2) := by omega
    simp only [plR, e, val_bind, hcP, hrw, ltC_val, h1, decide_true, if_true, h2, decide_false,
      Bool.false_eq_true, if_false, subC_val, Nat.add_sub_cancel_left, k.isLt, hsd]
    rfl
  · have e : ((Rk.rk (Sum.inl (Sum.inr (Sum.inr d)) : Ww u β t) : Fin _) : ℕ) =
        2 + (rW u β t + Rk.rk d) := rfl
    have hd := (Rk.rk d).isLt
    have h1 : 2 + (rW u β t + (Rk.rk d : ℕ)) < Rk.card (Pw u β t) := by
      have := Walsh.WG.card_Pw u β t
      have : Rk.card (Walsh.WG.Dw u β) = u + β := rfl
      omega
    have h2 : ¬ (2 + (rW u β t + (Rk.rk d : ℕ)) < 2) := by omega
    have h3 : ¬ (rW u β t + (Rk.rk d : ℕ) < rW u β t) := by omega
    simp only [plR, e, val_bind, hcP, hrw, ltC_val, h1, decide_true, if_true, h2, h3,
      decide_false, Bool.false_eq_true, if_false, subC_val, Nat.add_sub_cancel_left, hdat]
    rfl
  · have e : ((Rk.rk (Sum.inr s : Ww u β t) : Fin _) : ℕ) = Rk.card (Pw u β t) + Rk.rk s := rfl
    have h1 : ¬ (Rk.card (Pw u β t) + (Rk.rk s : ℕ) < Rk.card (Pw u β t)) := by omega
    simp only [plR, e, val_bind, hcP, ltC_val, h1, decide_false, Bool.false_eq_true, if_false,
      subC_val, Nat.add_sub_cancel_left, hsc]
    rfl

/-- **The counted word circuit** (`WordLay.wordG hq i ld`) with the loader given as its numbered
list `ld`: the loader, the copy of the enable `we` into mode wire `i`, the coherent circuit of
the word (with its field, `fullWSR`) on the placement `plR`, the copy and the loader again. -/
def wordGR (u β t : ℕ) (μR sdR datR scR : ℕ → Cnt ℕ) (we i : ℕ) (ld : List (Gate ℕ)) :
    Cnt (List (Gate ℕ)) := do
  let m ← μR i
  let c ← litC [Gate.cnot we m]
  let w ← Walsh.WG.fullWSR u β t (plR u β t μR sdR datR scR)
  let x₁ ← appendC ld c
  let x₂ ← appendC x₁ w
  let x₃ ← appendC x₂ c
  appendC x₃ ld

/-- **The word circuit relabelled by `f`.** -/
theorem wordGR_val (f : ι → ℕ) (L : Graded.Level.WordLay ι u β t) (hq : u + β ≠ 0) (i : Fin 2)
    (ld : List (Gate ι)) (μR sdR datR scR : ℕ → Cnt ℕ)
    (hμ : ∀ k : Fin 2, (μR k).val = f (L.μ k))
    (hsd : ∀ k : Fin (rW u β t), (sdR k).val = f (L.sd k))
    (hdat : ∀ v : Fin u ⊕ Fin β, (datR (Rk.rk v)).val = f (L.dat v))
    (hsc : ∀ v : Sw u β t, (scR (Rk.rk v)).val = f (L.sc v)) :
    (wordGR u β t μR sdR datR scR (f L.we) i (ld.map (Gate.map f))).val =
      (L.wordG hq i ld).map (Gate.map f) := by
  have hw := Walsh.WG.fullWSR_val (f ∘ L.pl) (plR u β t μR sdR datR scR)
    (fun v => plR_val f L μR sdR datR scR hμ hsd hdat hsc v) hq
  have e : (Gate.map f ∘ Gate.map L.pl) = Gate.map (f ∘ L.pl) := by
    funext x; cases x <;> rfl
  simp only [wordGR, val_bind, litC_val, appendC_val, hw, hμ, Graded.Level.WordLay.wordG,
    List.map_append, List.map_map, e]
  rfl

lemma length_wordGR (u β t : ℕ) (μR sdR datR scR : ℕ → Cnt ℕ) (we i : ℕ) (ld : List (Gate ℕ)) :
    (wordGR u β t μR sdR datR scR we i ld).val.length =
      2 * ld.length + 2 + (Walsh.WG.fullWSR u β t (plR u β t μR sdR datR scR)).val.length := by
  simp only [wordGR, val_bind, litC_val, appendC_val, List.length_append, List.length_cons,
    List.length_nil]
  ring

/-- The cost of the counted placement, on the ranks of the word's wires. -/
theorem plR_cost_le {Z : ℕ} (u β t : ℕ) (μR sdR datR scR : ℕ → Cnt ℕ) (r : ℕ)
    {cμ csd cdat csc : ℕ} (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z)
    (hr : r < Rk.card (Ww u β t)) (hμ : ∀ k, k < 2 → (μR k).cost ≤ cμ)
    (hsd : ∀ k, k < rW u β t → (sdR k).cost ≤ csd) (hdat : ∀ k, k < u + β → (datR k).cost ≤ cdat)
    (hsc : ∀ k, k < Rk.card (Sw u β t) → (scR k).cost ≤ csc) :
    (plR u β t μR sdR datR scR r).cost ≤ 20 * cB Z + cμ + csd + cdat + csc := by
  have hW := Walsh.WG.szW t (u + β)
  have cP := Walsh.WG.cardPR_cost_le hZ
  have cr := Walsh.WG.rWR_cost_le hZ
  have hcP := Walsh.WG.cardPR_val u β t
  have hrw := Walsh.WG.rWR_val u β t
  have e1 := Walsh.WG.card_Pw u β t
  have e2 := Walsh.WG.card_Sw u β t
  have e3 := Walsh.WG.card_Ww u β t
  have e4 := Walsh.WG.rW_eq (u := u) (β := β) (t := t)
  simp only [plR, cost_bind, ltC_cost, ltC_val, Level.CWg.cost_ite, subC_cost, subC_val, hcP,
    hrw, decide_eq_true_eq]
  split_ifs with h1 h2 h3
  · have := hμ r h2
    cn_bounds
    omega
  · have := hsd (r - 2) h3
    cn_bounds
    omega
  · have := hdat (r - 2 - rW u β t) (by omega)
    cn_bounds
    omega
  · have := hsc (r - Rk.card (Pw u β t)) (by omega)
    cn_bounds
    omega

/-- **The cost of the counted word circuit**: the mode wire, the copy, the coherent circuit of the
word with its field (`fullWSR_cost_le`, for a placement of cost at most `cpl` on the ranks) and
the concatenations (the loader twice, the circuit of the word twice). -/
theorem wordGR_cost_le {Z : ℕ} (u β t : ℕ) (μR sdR datR scR : ℕ → Cnt ℕ) (we i : ℕ)
    (ld : List (Gate ℕ)) {cμ cpl : ℕ} (hZ : 16 * (t + 1) * (t + 1) * (u + β + 1) < 2 ^ Z)
    (hq : u + β ≠ 0) (hnZ : u + β + (u + β) ≤ Z) (hμ : (μR i).cost ≤ cμ)
    (hpl : ∀ r, r < Rk.card (Ww u β t) → (plR u β t μR sdR datR scR r).cost ≤ cpl) :
    (wordGR u β t μR sdR datR scR we i ld).cost ≤ cμ + 1 +
      (cB Z + 2 ^ (2 * (u + β) + 2) * 64 * (u + β + 3) ^ 3 +
        (8 * t + 1) * (2 * t + 1) * ((u + β + (u + β) + 1) * (Z + 1)) *
          (380 * cB (Z + 1) + 20 * cpl + 110)) +
      (4 * ld.length + 2 * ((8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) +
        1) + (u + β)) + 8) + 8) := by
  simp only [wordGR, cost_bind, litC_cost, litC_val, appendC_cost, appendC_val,
    List.length_append, List.length_cons, List.length_nil]
  have h1 := Walsh.WG.fullWSR_cost_le (u := u) (β := β) (t := t) (Z := Z) hZ hpl hq hnZ
  have hl : (Walsh.WG.fullWSR u β t (plR u β t μR sdR datR scR)).val.length ≤
      (8 * t + 1) * (2 * (2 * (2 * t * (3 * (u + β) * (u + β) + (u + β))) + 1) + (u + β)) + 8 := by
    simp only [Walsh.WG.fullWSR, val_bind]
    exact Walsh.WG.length_fullWR_le _ _
  omega

end Word

end WordLay

end Level

/-! ### The decoders of the compact packed supply -/

namespace Level

namespace USup

namespace ULay

section Dec

variable {ι : Type} {Lx M q H w Rb nA g k : ℕ}

/-- **The counted decoders** (`ULay.dec encG enc`): the decoder of the group register `gBR`
into the group indicators `indR (encG a)` and the decoder of the entry register `eBR` into the
entry indicators `pIR (enc a)`, for counted encodings `encGR` (the value of `encG a`) and `encR`
(the rank of `enc a`) on the ranks of the bit strings. -/
def decR (g k : ℕ) (gBR eBR indR pIR encGR encR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let d₁ ← decoderR g gBR fun r => do
    let m ← encGR r
    indR m
  let d₂ ← decoderR k eBR fun r => do
    let p ← encR r
    pIR p
  appendC d₁ d₂

/-- **The decoders relabelled by `f`.** -/
theorem decR_val (f : ι → ℕ) (L : Graded.Level.USup.ULay ι Lx M q H w Rb nA g k)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (gBR eBR indR pIR encGR encR : ℕ → Cnt ℕ)
    (hgB : ∀ i : Fin g, (gBR i).val = f (L.gB i)) (heB : ∀ i : Fin k, (eBR i).val = f (L.eB i))
    (hind : ∀ a : Fin M, (indR a).val = f (L.W.indG a))
    (hpI : ∀ p : Fin q × Fin q, (pIR (Rk.rk p)).val = f (L.W.pI p))
    (hencG : ∀ a : Bits (Fin g), (encGR (Rk.rk a)).val = encG a)
    (henc : ∀ a : Bits (Fin k), (encR (Rk.rk a)).val = Rk.rk (enc a)) :
    (decR g k gBR eBR indR pIR encGR encR).val = (L.dec encG enc).map (Gate.map f) := by
  simp only [decR, val_bind, appendC_val, Graded.Level.USup.ULay.dec, List.map_append]
  rw [decoderR_val f g L.gB (L.W.indG ∘ encG) gBR _ hgB (fun a => by
      simp only [val_bind, hencG, Function.comp_apply, hind]),
    decoderR_val f k L.eB (L.W.pI ∘ enc) eBR _ heB (fun a => by
      simp only [val_bind, henc, Function.comp_apply, hpI])]

/-- The cost of the decoders, for families of cost at most `cg`, `ce` (registers), `cn`
(group indicators), `cp` (entry indicators), `cG`, `cE` (encodings) and `g + 1, k + 1 ≤ Z`. -/
theorem decR_cost_le {Z : ℕ} (g k : ℕ) (gBR eBR indR pIR encGR encR : ℕ → Cnt ℕ)
    {cg ce cn cp cG cE : ℕ} (hg : g + 1 ≤ Z) (hk : k + 1 ≤ Z)
    (hgB : ∀ i, i < g → (gBR i).cost ≤ cg) (heB : ∀ i, i < k → (eBR i).cost ≤ ce)
    (hind : ∀ r, (indR r).cost ≤ cn) (hpI : ∀ r, (pIR r).cost ≤ cp)
    (hencG : ∀ r, r < 2 ^ g → (encGR r).cost ≤ cG) (henc : ∀ r, r < 2 ^ k → (encR r).cost ≤ cE) :
    (decR g k gBR eBR indR pIR encGR encR).cost ≤
      2 ^ (g + 1) * (cg + (cG + cn) + (g + 1) * (8 * cB Z + 8)) +
        2 ^ (k + 1) * (ce + (cE + cp) + (k + 1) * (8 * cB Z + 8)) + 2 ^ (g + 1) := by
  simp only [decR, cost_bind, appendC_cost]
  have h1 := decoderR_cost_le (Z := Z) g gBR (fun r => do let m ← encGR r; indR m) cg
    (cG + cn) hg hgB (fun r hr => by
      simp only [cost_bind]
      have := hencG r hr
      have := hind (encGR r).val
      omega)
  have h2 := decoderR_cost_le (Z := Z) k eBR (fun r => do let p ← encR r; pIR p) ce
    (cE + cp) hk heB (fun r hr => by
      simp only [cost_bind]
      have := henc r hr
      have := hpI (encR r).val
      omega)
  have hl : (decoderR g gBR fun r => do let m ← encGR r; indR m).val.length + 1 ≤ 2 ^ (g + 1) := by
    rw [decoderR_val id g (fun i => (gBR i).val)
      (fun a => (do let m ← encGR (Rk.rk a); indR m : Cnt ℕ).val) gBR _ (fun _ => rfl)
      (fun _ => rfl), List.length_map, length_decoder]
    have := Nat.one_le_two_pow (n := g + 1)
    omega
  omega

end Dec

end ULay

/-! ### The placement of the packed bank -/

section BankLoc

open Graded.Supply (nEv evE encFin PkB PkS)

variable {M q H w Rb nA : ℕ}

/-- **The numbering of the wires of the packed bank** `PkB M q H w Rb nA` (Lemma 6.2 with the
events of `Supply/PackedLayout.lean`): the constructors in order (event ports `A` and `B`, group
indicators, tile ports `A` and `B`, banks `L` and `R`, shared routing ancillas; the index
registers are empty), each row-major in its arguments, with `E = nEv q H * w` ports of each event
kind. It is the explicit ranking of the packed bank, constructor by constructor
(`BatchW.proxyE`). -/
def pkbNum : PkB M q H w Rb nA → ℕ
  | .portA e i => (i : ℕ) + w * e
  | .portB e i => nEv q H * w + ((i : ℕ) + w * e)
  | .ind a => nEv q H * w + (nEv q H * w + a)
  | .tA t i => nEv q H * w + (nEv q H * w + (M + ((i : ℕ) + w * t)))
  | .tB t i => nEv q H * w + (nEv q H * w + (M +
      (nEv q H * w + ((i : ℕ) + w * t))))
  | .iL _ k' => k'.elim0
  | .iR _ k' => k'.elim0
  | .bL j i => nEv q H * w + (nEv q H * w + (M +
      (nEv q H * w + (nEv q H * w + ((i : ℕ) + w * j)))))
  | .bR j i => nEv q H * w + (nEv q H * w + (M +
      (nEv q H * w + (nEv q H * w + (Rb * w + ((i : ℕ) + w * j))))))
  | .anc n => nEv q H * w + (nEv q H * w + (M +
      (nEv q H * w + (nEv q H * w + (Rb * w + (Rb * w + n))))))

/-- The numbering `encFin` of the stored matrices of a triple is the rank. -/
lemma encFin_eq_rk (q : ℕ) (k : Parity.Enc q) :
    ((encFin q k : Fin (q * q + (q + q))) : ℕ) = (Rk.rk k : ℕ) := by
  rcases k with ⟨a, b⟩ | a | b
  · simp only [encFin, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, finProdFinEquiv_apply_val, Rk.rk_inl,
      Rk.rk_pair, Rk.rk_fin, Rk.card_fin]
  · rfl
  · rfl

/-- **The event `e` is the pair of rank `e`**: `rk (evE e) = e`. -/
lemma rk_evE_eq (q H : ℕ) (e : Fin (nEv q H)) :
    (Rk.rk (evE q H e) : ℕ) = e := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective e
  obtain ⟨k, rfl⟩ := (encFin q).surjective b
  have h : evE q H (finProdFinEquiv (a, encFin q k)) = (a, k) := by
    simp [evE]
  rw [h, Rk.rk_pair, finProdFinEquiv_apply_val, encFin_eq_rk]
  simp only [Rk.card_sum, Rk.card_prod, Rk.card_fin, Rk.rk_fin]

/-- A port `i < w` of an event `e < n` has a number below `n w`. -/
lemma port_lt_ports {i e w n : ℕ} (hi : i < w) (he : e < n) : i + w * e < n * w := by
  have := Nat.mul_le_mul_right w (show e + 1 ≤ n from he)
  nlinarith

/-- The counted number `nEv q H * w` of the event ports of each kind. -/
def portsR (q H w : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let q2 ← addN q q
  let nE ← addN qq q2
  let n ← mulC H nE
  mulC n w

lemma portsR_val (q H w : ℕ) : (portsR q H w).val = nEv q H * w := rfl

/-- The counted rank `L + 3q² + 2q + 6wH + x` in `Reg L q H w` of the wire at position `x` of the
stored registers. -/
def stOffR (L q H w x : ℕ) : Cnt ℕ := do
  let qq ← mulC q q
  let ww ← addN w w
  let w3 ← mulC 3 ww
  let hy ← mulC H w3
  let s₀ ← addN hy x
  let s₁ ← addN qq s₀
  let s₂ ← addN qq s₁
  let s₃ ← addN q s₂
  let s₄ ← addN q s₃
  let s₅ ← addN qq s₄
  addN L s₅

lemma stOffR_val (L q H w x : ℕ) : (stOffR L q H w x).val =
    L + (q * q + (q + (q + (q * q + (q * q + (H * (3 * (w + w)) + x)))))) := rfl

/-- **The counted position of a wire of the packed bank** (`bankLoc`): the rank in
`Reg (Lx + M) q H w ⊕ PkS q H w Rb nA` of the image of the wire numbered `r` (`pkbNum`). The event
port `A` (port `B`) `i` of event `e` is bit `i` (bit `w + i`) of the stored register of `evE e`,
of rank `L + 3q² + 2q + 6wH + (i + 2we)` with `L = Lx + M` (for `r = i + we`, `i + 2we` is
`r + (r - r % w)`); the group indicator `a` is label wire `Lx + a`; the tile ports, the banks and
the ancillas are the wires of `PkS` in the same order, after the `|Reg L q H w|` register wires
(`|Reg L q H w| = L + 3q² + 2q + 6wH + 2E`). -/
def bankLocR (Lx M q H w : ℕ) (r : ℕ) : Cnt ℕ := do
  let E ← portsR q H w
  let L ← addN Lx M
  let c₁ ← ltC r E
  if c₁ then do
    let i ← modC r w
    let d ← subC r i
    let x ← addN r d
    stOffR L q H w x
  else do
    let r₁ ← subC r E
    let c₂ ← ltC r₁ E
    if c₂ then do
      let i ← modC r₁ w
      let d ← subC r₁ i
      let x₀ ← addN r₁ d
      let x ← addN w x₀
      stOffR L q H w x
    else do
      let r₂ ← subC r₁ E
      let c₃ ← ltC r₂ M
      if c₃ then addN Lx r₂
      else do
        let s ← subC r₂ M
        let E₂ ← addN E E
        let x ← addN E₂ s
        stOffR L q H w x

/-- The rank of bit `j` of the stored register of event `e` (the stored matrix `(evE e).2` of the
triple `(evE e).1`) is `L + 3q² + 2q + 6wH + (j + 2we)`. -/
lemma rk_stored_bit (L : ℕ) (e : Fin (nEv q H)) (j : Fin (w + w)) :
    (Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      ((evE q H e).1, (evE q H e).2, j))))))) :
        Graded.Supply.Reg L q H w) : ℕ) =
      L + (q * q + (q + (q + (q * q + (q * q + (H * (3 * (w + w)) +
        ((j : ℕ) + (w + w) * e))))))) := by
  have he := rk_evE_eq q H e
  rw [Rk.rk_pair] at he
  simp only [Rk.card_sum, Rk.card_prod, Rk.card_fin, Rk.rk_fin] at he
  simp only [Rk.rk_inr, Rk.rk_pair, Rk.card_fin, Rk.rk_fin, Rk.card_prod, Rk.card_sum]
  rw [← he]
  ring

/-- **The position of a wire of the packed bank relabelled**: `bankLocR` at the number
`pkbNum x` is the rank of `bankLoc x`. -/
theorem bankLocR_val (Lx : ℕ) (x : PkB M q H w Rb nA) :
    (bankLocR Lx M q H w (pkbNum x)).val =
      (Rk.rk (Graded.Level.USup.bankLoc Lx M q H w Rb nA x) : ℕ) := by
  have hE2 : nEv q H * w + nEv q H * w =
      H * ((q * q + (q + q)) * (w + w)) := by
    simp only [nEv]; ring
  cases x with
  | portA e i =>
    have h1 : (i : ℕ) + w * e < nEv q H * w := port_lt_ports i.isLt e.isLt
    have hm : ((i : ℕ) + w * e) % w = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    simp only [bankLocR, pkbNum, val_bind, portsR_val, addN_val, ltC_val, h1, decide_true,
      if_true, modC_val, hm, subC_val, Nat.add_sub_cancel_left, stOffR_val,
      Graded.Level.USup.bankLoc, Rk.rk_inl]
    rw [rk_stored_bit]
    simp only [Fin.val_castAdd]
    ring
  | portB e i =>
    have h1 : (i : ℕ) + w * e < nEv q H * w := port_lt_ports i.isLt e.isLt
    have h0 : ¬ (nEv q H * w + ((i : ℕ) + w * e) < nEv q H * w) := by
      omega
    have hm : ((i : ℕ) + w * e) % w = i := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    simp only [bankLocR, pkbNum, val_bind, portsR_val, addN_val, ltC_val, h0, h1, decide_true,
      decide_false, Bool.false_eq_true, if_false, if_true, modC_val, hm, subC_val,
      Nat.add_sub_cancel_left, stOffR_val, Graded.Level.USup.bankLoc, Rk.rk_inl]
    rw [rk_stored_bit]
    simp only [Fin.val_natAdd]
    ring
  | ind a =>
    have h0 : ¬ (nEv q H * w + (nEv q H * w + (a : ℕ)) <
        nEv q H * w) := by omega
    have h1 : ¬ (nEv q H * w + (a : ℕ) < nEv q H * w) := by omega
    have h2 : (a : ℕ) < M := a.isLt
    simp only [bankLocR, pkbNum, val_bind, portsR_val, addN_val, ltC_val, h0, h1, h2,
      decide_true, decide_false, Bool.false_eq_true, if_false, if_true, subC_val,
      Nat.add_sub_cancel_left, Graded.Level.USup.bankLoc, Rk.rk_inl, Rk.rk_fin, Fin.val_natAdd]
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ =>
    simp only [bankLocR, pkbNum, val_bind, portsR_val, addN_val, ltC_val, subC_val,
      CWg.val_ite, decide_eq_true_eq, stOffR_val, Graded.Level.USup.bankLoc, Rk.rk_inr,
      Rk.rk_inl, Rk.rk_fin, Rk.rk_pair, Rk.card_fin, Rk.card_prod, Rk.card_sum]
    split_ifs <;> omega

/-- The numbers handled by the placement of the packed bank are below
`bkBound L q H w + 2r`: the register wires `|Reg L q H w|` with some slack. -/
abbrev bkBound (L q H w : ℕ) : ℕ :=
  L + (q * q + (q + (q + (q * q + (q * q + (H * (3 * (w + w)) +
    H * ((q * q + (q + q)) * (w + w)))))))) + (H * (q * q + (q + q)) + H + 4 * (w + w) + 3)

/-- The cost of the number of event ports. -/
lemma portsR_cost_le {Z : ℕ} (q H w : ℕ)
    (hZ : q * q + (q + q) + H * (q * q + (q + q)) + H + w < 2 ^ Z) :
    (portsR q H w).cost ≤ 5 * cB Z := by
  simp only [portsR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  cn_bounds
  omega

/-- The cost of a rank in the stored registers. -/
lemma stOffR_cost_le {Z : ℕ} (L q H w x : ℕ)
    (hZ : L + (q * q + (q + (q + (q * q + (q * q + (H * (3 * (w + w)) + x)))))) +
      (H + 3 * (w + w) + 3) < 2 ^ Z) :
    (stOffR L q H w x).cost ≤ 11 * cB Z := by
  simp only [stOffR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  cn_bounds
  omega

/-- The position of a wire of the packed bank is below `bkBound (Lx + M) q H w + 2r`. -/
lemma bankLocR_val_le (Lx M q H w r : ℕ) :
    (bankLocR Lx M q H w r).val ≤ bkBound (Lx + M) q H w + (r + r) := by
  have hE2 : nEv q H * w + nEv q H * w =
      H * ((q * q + (q + q)) * (w + w)) := by
    simp only [nEv]; ring
  have hm1 := Nat.mod_le r w
  have hm2 := Nat.mod_le (r - nEv q H * w) w
  simp only [bankLocR, val_bind, portsR_val, addN_val, ltC_val, modC_val, subC_val, stOffR_val,
    CWg.val_ite, decide_eq_true_eq, bkBound]
  split_ifs <;> omega

/-- The cost of the position of a wire of the packed bank: at most `30` operations on numbers
below `2^Z`. -/
theorem bankLocR_cost_le {Z : ℕ} (Lx M q H w r : ℕ)
    (hZ : bkBound (Lx + M) q H w + (r + r) < 2 ^ Z) :
    (bankLocR Lx M q H w r).cost ≤ 30 * cB Z := by
  have hE2 : nEv q H * w + nEv q H * w =
      H * ((q * q + (q + q)) * (w + w)) := by
    simp only [nEv]; ring
  have hm1 := Nat.mod_le r w
  have hm2 := Nat.mod_le (r - nEv q H * w) w
  dsimp only [bkBound] at hZ
  have hP := portsR_cost_le (Z := Z) q H w (by omega)
  simp only [bankLocR, cost_bind, portsR_val, addN_cost, addN_val, ltC_cost, ltC_val,
    modC_cost, modC_val, subC_cost, subC_val, CWg.cost_ite, decide_eq_true_eq]
  split_ifs
  · have h1 := stOffR_cost_le (Z := Z) (Lx + M) q H w (r + (r - r % w)) (by omega)
    cn_bounds
    omega
  · have h1 := stOffR_cost_le (Z := Z) (Lx + M) q H w
      (w + (r - nEv q H * w + (r - nEv q H * w -
        (r - nEv q H * w) % w))) (by omega)
    cn_bounds
    omega
  · cn_bounds
    omega
  · have h1 := stOffR_cost_le (Z := Z) (Lx + M) q H w
      (nEv q H * w + nEv q H * w +
        (r - nEv q H * w - nEv q H * w - M)) (by omega)
    cn_bounds
    omega

/-- The counted number `|Reg L q H w|` of the supply's register wires. -/
def regCardR (L q H w : ℕ) : Cnt ℕ := do
  let E ← portsR q H w
  let E₂ ← addN E E
  stOffR L q H w E₂

lemma regCardR_val (L q H w : ℕ) :
    (regCardR L q H w).val = Rk.card (Graded.Supply.Reg L q H w) := by
  have hE2 : nEv q H * w + nEv q H * w =
      H * ((q * q + (q + q)) * (w + w)) := by
    simp only [nEv]; ring
  simp only [regCardR, val_bind, portsR_val, addN_val, stOffR_val, Rk.card_sum, Rk.card_prod,
    Rk.card_fin, hE2]

/-- The cost of the number of register wires. -/
lemma regCardR_cost_le {Z : ℕ} (L q H w : ℕ) (hZ : bkBound L q H w < 2 ^ Z) :
    (regCardR L q H w).cost ≤ 17 * cB Z := by
  have hE2 : nEv q H * w + nEv q H * w =
      H * ((q * q + (q + q)) * (w + w)) := by
    simp only [nEv]; ring
  dsimp only [bkBound] at hZ
  have hP := portsR_cost_le (Z := Z) q H w (by omega)
  have hS := stOffR_cost_le (Z := Z) L q H w
    (nEv q H * w + nEv q H * w) (by omega)
  simp only [regCardR, cost_bind, portsR_val, addN_cost, addN_val]
  cn_bounds
  omega

/-- **The counted placement of the packed bank** (`ULay.bk`) at the wire numbered `r` (`pkbNum`):
the counted numbering `eR` of the supply's registers (on the ranks of `Reg (Lx + M) q H w`) at the
position `bankLocR` if it is a register wire, otherwise the counted numbering `fR` of the bank's
scratch (on the ranks of `PkS`) past the register wires. -/
def bkR (Lx M q H w : ℕ) (eR fR : ℕ → Cnt ℕ) (r : ℕ) : Cnt ℕ := do
  let v ← bankLocR Lx M q H w r
  let L ← addN Lx M
  let cR ← regCardR L q H w
  let c ← ltC v cR
  if c then eR v else do
    let s ← subC v cR
    fR s

/-- **The placement of the packed bank relabelled by `f`.** -/
theorem bkR_val {ι : Type} {Lx g k : ℕ} (f : ι → ℕ)
    (L : Graded.Level.USup.ULay ι Lx M q H w Rb nA g k) (eR fR : ℕ → Cnt ℕ)
    (he : ∀ v : Graded.Supply.Reg (Lx + M) q H w, (eR (Rk.rk v)).val = f (L.W.e v))
    (hf : ∀ s : PkS q H w Rb nA, (fR (Rk.rk s)).val = f (L.f s))
    (x : PkB M q H w Rb nA) :
    (bkR Lx M q H w eR fR (pkbNum x)).val = f (L.bk x) := by
  simp only [bkR, val_bind, bankLocR_val, addN_val, regCardR_val, ltC_val, CWg.val_ite,
    decide_eq_true_eq, subC_val]
  show _ = f (Sum.elim L.W.e L.f (Graded.Level.USup.bankLoc Lx M q H w Rb nA x))
  generalize Graded.Level.USup.bankLoc Lx M q H w Rb nA x = u
  rcases u with y | s
  · rw [Rk.rk_inl, if_pos (Rk.rk y).isLt, he]; rfl
  · rw [Rk.rk_inr, if_neg (by omega), Nat.add_sub_cancel_left, hf]; rfl

/-- The cost of the placement of the packed bank, for numberings of cost at most `ce`, `cf`. -/
theorem bkR_cost_le {Z ce cf : ℕ} (Lx M q H w : ℕ) (eR fR : ℕ → Cnt ℕ) (r : ℕ)
    (hZ : bkBound (Lx + M) q H w + (r + r) < 2 ^ Z)
    (he : ∀ v, (eR v).cost ≤ ce) (hf : ∀ s, (fR s).cost ≤ cf) :
    (bkR Lx M q H w eR fR r).cost ≤ 50 * cB Z + ce + cf := by
  have h1 := bankLocR_cost_le (Z := Z) Lx M q H w r hZ
  have h2 := bankLocR_val_le Lx M q H w r
  have h3 := regCardR_cost_le (Z := Z) (Lx + M) q H w (by omega)
  have h4 := regCardR_val (Lx + M) q H w
  simp only [Rk.card_sum, Rk.card_prod, Rk.card_fin] at h4
  dsimp only [bkBound] at hZ h2
  simp only [bkR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
    subC_val, CWg.cost_ite, decide_eq_true_eq]
  generalize (bankLocR Lx M q H w r).val = v at *
  generalize (regCardR (Lx + M) q H w).val = cR at *
  have h5 := he v
  have h6 := hf (v - cR)
  split_ifs
  · cn_bounds
    omega
  · cn_bounds
    omega

end BankLoc

end USup

/-! ### The time slots of the recursion -/

section Slots

/-- **The counted number of phase states per call** (`Level.nbOf`): two at a leaf, one at a
node. -/
def nbOfR (h : ℕ) : Cnt ℕ := do
  let c ← eqN h 0
  pure (if c then 2 else 1)

lemma nbOfR_val (h : ℕ) : (nbOfR h).val = Graded.Level.nbOf h := by
  cases h <;> simp [nbOfR, Graded.Level.nbOf]

lemma nbOfR_cost_le {Z : ℕ} (h : ℕ) (hZ : h < 2 ^ Z) : (nbOfR h).cost ≤ cB Z := by
  simp only [nbOfR, cost_bind, eqN_cost, cost_pure, add_zero]
  exact cN_le_cB hZ (lt_of_le_of_lt (Nat.zero_le h) hZ)

/-- **The counted number of triples** (`Level.Hn l h = nbOf h · 2^{hcL l h}`), with the number
of group bits `hc = hcL l h` as input. -/
def HnR (h hc : ℕ) : Cnt ℕ := do
  let nb ← nbOfR h
  let p ← pow2C hc
  mulC nb p

lemma HnR_val (l h : ℕ) : (HnR h (Round.hcL l h)).val = Graded.Level.Hn l h := by
  simp only [HnR, val_bind, mulC_val, pow2C_val, nbOfR_val, Graded.Level.Hn]

lemma HnR_cost_le {Z : ℕ} (h hc : ℕ) (hZ : 2 * 2 ^ hc < 2 ^ Z) (hh : h < 2 ^ Z)
    (hcZ : hc + 1 ≤ Z) : (HnR h hc).cost ≤ (hc + 2) * cB Z := by
  simp only [HnR, cost_bind, mulC_cost, pow2C_val]
  have h1 := nbOfR_cost_le h hh
  have h2 := pow2C_cost_le hc
  have h3 : hc * cB (hc + 1) ≤ hc * cB Z := Nat.mul_le_mul_left _ (cB_mono hcZ)
  have hnb : (nbOfR h).val ≤ 2 := by rw [nbOfR_val]; cases h <;> simp [Graded.Level.nbOf]
  have := Nat.one_le_two_pow (n := hc)
  have h4 := cN_le_cB (Z := Z) (a := (nbOfR h).val) (b := 2 ^ hc) (by omega) (by omega)
  have e : (hc + 2) * cB Z = hc * cB Z + 2 * cB Z := by ring
  omega

lemma map_rk_csL (l h : ℕ) :
    (Graded.Level.csL l h).map (fun t => ((Rk.rk t : Fin (Rk.card (Sec2.Col (Round.hcL l h)))) :
      ℕ)) = List.range (2 ^ Round.hcL l h) := by
  have e : (fun t : Sec2.Col (Round.hcL l h) => ((Rk.rk t : Fin _) : ℕ)) = Sec2.cval :=
    funext fun t => Sec2.rk_col t
  rw [e, Graded.Level.csL, List.map_reverse, Sec2.colList_cval, List.reverse_reverse]

/-- **The counted ranks of the colours in the order of the time slots** (`Level.csL`): the
ranks of `Sec2.colList`, reversed (`0, 1, …, 2^{hc} − 1`). -/
def csLR (hc : ℕ) : Cnt (List ℕ) := do
  let l ← Sec2.colListR hc
  reverseC l

lemma csLR_val (l h : ℕ) :
    (csLR (Round.hcL l h)).val = (Graded.Level.csL l h).map fun t => (Rk.rk t : ℕ) := by
  simp only [csLR, val_bind, reverseC_val, Sec2.colListR_val, Graded.Level.csL, List.map_reverse]

lemma csLR_cost_le {Z : ℕ} (hc : ℕ) (hZ : hc ≤ Z) :
    (csLR hc).cost ≤ 2 ^ (hc + 1) * (cB Z + 3) + hc * hc * cB Z + hc + 1 + 2 ^ hc := by
  simp only [csLR, cost_bind, reverseC_cost, Sec2.length_colListR]
  have := Sec2.colListR_cost_le hc hZ
  omega

/-- **The counted time slot of a triple** (`Level.slotOf`): `c / nbOf h`. -/
def slotOfR (h c : ℕ) : Cnt ℕ := do
  let nb ← nbOfR h
  divC c nb

/-- **The counted bundle position of a triple** (`Level.bunOf`): `c mod nbOf h`. -/
def bunOfR (h c : ℕ) : Cnt ℕ := do
  let nb ← nbOfR h
  modC c nb

lemma slotOfR_val (l h : ℕ) (c : Fin (Graded.Level.Hn l h)) :
    (slotOfR h c).val = (Graded.Level.slotOf l h c : ℕ) := by
  simp only [slotOfR, val_bind, divC_val, nbOfR_val, Graded.Level.slotOf]

lemma bunOfR_val (l h : ℕ) (c : Fin (Graded.Level.Hn l h)) :
    (bunOfR h c).val = (Graded.Level.bunOf l h c : ℕ) := by
  simp only [bunOfR, val_bind, modC_val, nbOfR_val, Graded.Level.bunOf]

lemma slotOfR_cost_le {Z : ℕ} (h c : ℕ) (hh : h < 2 ^ Z) (hc : c < 2 ^ Z) (h2 : 2 < 2 ^ Z) :
    (slotOfR h c).cost ≤ 2 * cB Z := by
  simp only [slotOfR, cost_bind, divC_cost]
  have h1 := nbOfR_cost_le h hh
  have hnb : (nbOfR h).val ≤ 2 := by rw [nbOfR_val]; cases h <;> simp [Graded.Level.nbOf]
  have h3 := cN_le_cB (Z := Z) (a := c) (b := (nbOfR h).val) hc (by omega)
  omega

lemma bunOfR_cost_le {Z : ℕ} (h c : ℕ) (hh : h < 2 ^ Z) (hc : c < 2 ^ Z) (h2 : 2 < 2 ^ Z) :
    (bunOfR h c).cost ≤ 2 * cB Z := by
  simp only [bunOfR, cost_bind, modC_cost]
  have h1 := nbOfR_cost_le h hh
  have hnb : (nbOfR h).val ≤ 2 := by rw [nbOfR_val]; cases h <;> simp [Graded.Level.nbOf]
  have h3 := cN_le_cB (Z := Z) (a := c) (b := (nbOfR h).val) hc (by omega)
  omega

/-- **The counted colour of a time slot** (`Level.colF`), as its rank: the slot itself. -/
def colFR (i : ℕ) : Cnt ℕ := pure i

lemma colFR_val (l h : ℕ) (i : Fin (2 ^ Round.hcL l h)) :
    (colFR i).val = ((Rk.rk (Graded.Level.colF l h i) : Fin _) : ℕ) := by
  have e := congrArg (fun L => L[(i : ℕ)]?) (map_rk_csL l h)
  simp only [List.getElem?_map, List.getElem?_range i.isLt] at e
  rw [Graded.Level.colF, List.get_eq_getElem]
  have hi : (i : ℕ) < (Graded.Level.csL l h).length := by
    rw [Graded.Level.length_csL]; exact i.isLt
  rw [List.getElem?_eq_getElem hi] at e
  simp only [Option.map_some, Option.some.injEq] at e
  exact e.symm

/-- A bit of a function `Fin n → Bool` from its rank: bit `k` is the binary digit `k` of the
rank. -/
lemma fun_bool_apply_eq {n : ℕ} (t : Fin n → Bool) (k : Fin n) :
    t k = decide ((Rk.rk t : ℕ) / 2 ^ (k : ℕ) % 2 = 1) := by
  conv_lhs => rw [← Rk.unrk_rk t]
  show Rk.unrk (finFunctionFinEquiv.symm (Rk.rk t) k) = _
  show decide ((finFunctionFinEquiv.symm (Rk.rk t) k : ℕ) = 1) = _
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

/-- **The counted bits of the colour of a time slot**: bit `k` of the colour of slot `i` is the
binary digit `k` of `i`. -/
def colFBitR (i k : ℕ) : Cnt Bool := do
  let p ← pow2C k
  let x ← divC i p
  let b ← modC x 2
  eqN b 1

lemma colFBitR_val (l h : ℕ) (i : Fin (2 ^ Round.hcL l h)) (k : Fin (Round.hcL l h)) :
    (colFBitR i k).val = Graded.Level.colF l h i k := by
  rw [fun_bool_apply_eq (Graded.Level.colF l h i) k, ← colFR_val l h i]
  simp [colFBitR, colFR, pow2C_val]

lemma colFBitR_cost_le {Z : ℕ} (i k : ℕ) (hi : i < 2 ^ Z) (hk : k + 2 ≤ Z) :
    (colFBitR i k).cost ≤ (k + 3) * cB Z := by
  simp only [colFBitR, cost_bind, divC_cost, modC_cost, eqN_cost, pow2C_val, divC_val, modC_val]
  have h1 := pow2C_cost_le k
  have h2 : k * cB (k + 1) ≤ k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
  have hp : 2 ^ k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : 4 ≤ 2 ^ Z := by
    have : 2 ^ 2 ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have c1 := cN_le_cB (Z := Z) (a := i) (b := 2 ^ k) hi hp
  have c2 := cN_le_cB (Z := Z) (a := i / 2 ^ k) (b := 2)
    (lt_of_le_of_lt (Nat.div_le_self _ _) hi) (by omega)
  have c3 := cN_le_cB (Z := Z) (a := i / 2 ^ k % 2) (b := 1)
    (by have := Nat.mod_lt (i / 2 ^ k) (show 0 < 2 by norm_num); omega) (by omega)
  have e : (k + 3) * cB Z = k * cB Z + 3 * cB Z := by ring
  omega

end Slots

end Level

end Gen

end Graded
