import GradedSynthesis.Gen.LeafCirc
import GradedSynthesis.Gen.Reg
import GradedSynthesis.Lookup.SelLeaf

/-!
# Counted generation of the leaf lookups and the selected leaf call (Section 7.1)

The selected leaf call `SelLeaf.call P corr₁ corr₂` loads a program word into the leaf
program register by one XOR lookup (`XorLk.Wires.circ`), runs the leaf circuit, and erases the
word by a second lookup. A lookup consumes one pending phase state (`Circ.feedWith`): its circuit
is the gate list `pre`, the consumption on the resource `res` through the port `port` with the
correction rule `corr`, and the gate list `post`. This file generates, on wire numbers
(Theorem 2.2):

* the enumerations and tables of `LeafCall/Table.lean`: `wdR` (`LeafCall.wd`), the ranks of
  `LeafCall.eIdx`, `LeafCall.rIdx` (`rIdxR`), `LeafCall.hiIx`, `LeafCall.loIx` (the identity on
  numbers), and the entries of `LeafCall.tableMatF` (`tableMatFR`, as `Bool` with
  `bv (…).val` the `ZMod 2` entry);
* for a lookup with a counted numbering `eR` of its registers on their ranks: the ranks of the
  registers (`regOff`, `regOffR`), the wire families `labR`, `hiR`, `loR`, `dstR`, `paR`, `pbR`,
  `indR`, `resR` (and `port`, `paHi`, `pbLo` through `paR`, `pbR`), the gate lists
  `decHiR`, `decLoR`, `copyIdxR`, `copiesR`, `prepRR`, `preR`, `postR`, the registers of the
  consumption `resListR`, `portListR`, and the tables `tabZR`, `lkFR`, `lkQR` (counted entries
  of `XorLk.Wires.tabZ`, `lkF`, `lkQ`);
* for the selected call on `SelLeaf.SW` with a counted numbering on its ranks: the placement of
  the lookup registers `eLkR` (`SelLeaf.eLk`), the placements `SelLeaf.gI` (the identity on
  ranks, `rk_gI`), `cWR` (`SelLeaf.cW`), the interpreter `cIR` (`SelLeaf.cI`), and the parts of
  `SelLeaf.call` (`call_eq`: gates, consumption, gates, consumption, gates).
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

/-! ### Tables and enumerations -/

namespace LeafCall

/-- **The table width** `LeafCall.wd ah al K = max (2^ah) (2^al K)`. -/
def wdR (ah al K : ℕ) : Cnt ℕ := do
  let a ← pow2C ah
  let b ← pow2C al
  let c ← mulC b K
  let d ← ltC a c
  pure (if d then c else a)

@[simp] lemma wdR_val (ah al K : ℕ) : (wdR ah al K).val = _root_.Graded.LeafCall.wd ah al K := by
  simp only [wdR, val_bind, pow2C_val, mulC_val, ltC_val, val_pure]
  by_cases h : 2 ^ ah < 2 ^ al * K
  · simp [h, max_eq_right h.le]
  · simp [h, max_eq_left (not_lt.1 h)]

lemma wdR_cost_le {Z : ℕ} (ah al K : ℕ) (hZ : 2 ^ ah + 2 ^ al * K < 2 ^ Z) (hah : ah + 1 ≤ Z)
    (hal : al + 1 ≤ Z) : (wdR ah al K).cost ≤ (ah + al + 2) * cB Z := by
  have h1 := pow2C_cost_le ah
  have h2 := pow2C_cost_le al
  have e1 : ah * cB (ah + 1) ≤ ah * cB Z := Nat.mul_le_mul_left _ (cB_mono hah)
  have e2 : al * cB (al + 1) ≤ al * cB Z := Nat.mul_le_mul_left _ (cB_mono hal)
  have hal' : 2 ^ al < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p1 := Nat.two_pow_pos ah
  have p2 := Nat.two_pow_pos al
  have hK : K < 2 ^ Z := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; exact Nat.two_pow_pos Z
    · have : K ≤ 2 ^ al * K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos al)
      omega
  have e3 : cN (2 ^ al) K ≤ cB Z := cN_le_cB hal' hK
  have e4 : cN (2 ^ ah) (2 ^ al * K) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [wdR, cost_bind, pow2C_val, mulC_cost, mulC_val, ltC_cost, cost_pure]
  nlinarith

/-- `LeafCall.eIdx ah i` has rank `i`. -/
lemma rk_eIdx (ah : ℕ) (i : Fin (2 ^ ah)) :
    ((Rk.rk (_root_.Graded.LeafCall.eIdx ah i) : Fin (Rk.card (Bits (Fin ah)))) : ℕ) = i := by
  have h := Rk.eqvOfCard_apply (α := Bits (Fin ah)) (n := 2 ^ ah) rfl
    ((Rk.eqvOfCard (α := Bits (Fin ah)) (n := 2 ^ ah) rfl).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- `LeafCall.rIdx al K j` has rank `j`. -/
lemma rk_rIdx (al K : ℕ) (j : Fin (2 ^ al * K)) :
    ((Rk.rk (_root_.Graded.LeafCall.rIdx al K j) : Fin (Rk.card (Bits (Fin al) × Fin K))) : ℕ) =
      j := by
  have h := Rk.eqvOfCard_apply (α := Bits (Fin al) × Fin K) (n := 2 ^ al * K) rfl
    ((Rk.eqvOfCard (α := Bits (Fin al) × Fin K) (n := 2 ^ al * K) rfl).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **The parts of a register bit index** (`LeafCall.rIdx`): the rank `j / K` of the low address
and the bit `j % K`. -/
def rIdxR (K j : ℕ) : Cnt (ℕ × ℕ) := do
  let q ← divC j K
  let r ← modC j K
  pure (q, r)

theorem rIdxR_val (al K : ℕ) (j : Fin (2 ^ al * K)) :
    (rIdxR K j).val = (((Rk.rk (_root_.Graded.LeafCall.rIdx al K j).1 :
      Fin (Rk.card (Bits (Fin al)))) : ℕ), ((_root_.Graded.LeafCall.rIdx al K j).2 : ℕ)) := by
  have h0 := rk_rIdx al K j
  rw [Rk.rk_pair] at h0
  have h : (((_root_.Graded.LeafCall.rIdx al K j).2 : Fin K) : ℕ) + K *
      ((Rk.rk (_root_.Graded.LeafCall.rIdx al K j).1 : Fin (Rk.card (Bits (Fin al)))) : ℕ) =
      j := h0
  have hk := ((_root_.Graded.LeafCall.rIdx al K j).2).isLt
  simp only [rIdxR, val_bind, divC_val, modC_val, val_pure, Prod.mk.injEq]
  have hK : 0 < K := by omega
  rw [← h]
  constructor
  · rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]

lemma rIdxR_cost_le {Z : ℕ} (K j : ℕ) (hZ : K + j < 2 ^ Z) : (rIdxR K j).cost ≤ 2 * cB Z := by
  have e1 : cN j K ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [rIdxR, cost_bind, divC_cost, modC_cost, cost_pure]
  omega

/-- `LeafCall.hiIx`, `LeafCall.loIx`: the identity on numbers. -/
lemma hiIx_val' (ah al K : ℕ) (i : Fin (2 ^ ah)) :
    ((_root_.Graded.LeafCall.hiIx ah al K i : Fin (_root_.Graded.LeafCall.wd ah al K)) : ℕ) = i :=
  rfl

lemma loIx_val' (ah al K : ℕ) (j : Fin (2 ^ al * K)) :
    ((_root_.Graded.LeafCall.loIx ah al K j : Fin (_root_.Graded.LeafCall.wd ah al K)) : ℕ) = j :=
  rfl

/-- **The entries of the padded table matrix** (`LeafCall.tableMatF`): `P2h = 2^ah`,
`P2lK = 2^al K`, the table function `tfR` on the ranks of the address parts. -/
def tableMatFR (P2h P2lK K : ℕ) (tfR : ℕ → ℕ → ℕ → Cnt Bool) (i j : ℕ) : Cnt Bool := do
  let c₁ ← ltC i P2h
  if c₁ then do
    let c₂ ← ltC j P2lK
    if c₂ then do
      let p ← rIdxR K j
      tfR i p.1 p.2
    else pure false
  else pure false

/-- **The table matrix, entrywise.** -/
theorem tableMatFR_val {ah al K : ℕ} (tf : Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2)
    (tfR : ℕ → ℕ → ℕ → Cnt Bool)
    (htf : ∀ (h : Bits (Fin ah)) (β : Bits (Fin al)) (k : Fin K),
      bv (tfR (Rk.rk h : Fin (Rk.card (Bits (Fin ah))))
        (Rk.rk β : Fin (Rk.card (Bits (Fin al)))) k).val = tf h β k)
    (i j : Fin (_root_.Graded.LeafCall.wd ah al K)) :
    bv (tableMatFR (2 ^ ah) (2 ^ al * K) K tfR i j).val =
      _root_.Graded.LeafCall.tableMatF tf i j := by
  unfold _root_.Graded.LeafCall.tableMatF
  rw [Matrix.of_apply]
  by_cases h1 : (i : ℕ) < 2 ^ ah
  · by_cases h2 : (j : ℕ) < 2 ^ al * K
    · rw [dif_pos ⟨h1, h2⟩]
      have hr := rIdxR_val al K ⟨j, h2⟩
      simp only [tableMatFR, val_bind, ltC_val, decide_eq_true h1, decide_eq_true h2, ↓reduceIte]
      rw [show (rIdxR K j).val = (rIdxR K (⟨j, h2⟩ : Fin (2 ^ al * K))).val from rfl, hr]
      have hi := rk_eIdx ah ⟨i, h1⟩
      rw [← htf]
      simp only [hi]
    · rw [dif_neg (fun h => h2 h.2)]
      simp [tableMatFR, h1, h2, bv]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [tableMatFR, h1, bv]

lemma tableMatFR_cost_le {Z : ℕ} (P2h P2lK K : ℕ) (tfR : ℕ → ℕ → ℕ → Cnt Bool) (i j ct : ℕ)
    (hZ : i + j + P2h + P2lK + K < 2 ^ Z)
    (ht : ∀ a b c, (tfR a b c).cost ≤ ct) :
    (tableMatFR P2h P2lK K tfR i j).cost ≤ 4 * cB Z + ct := by
  have e1 : cN i P2h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN j P2lK ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 := rIdxR_cost_le (Z := Z) K j (by omega)
  unfold tableMatFR
  by_cases h1 : i < P2h
  · by_cases h2 : j < P2lK
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_true h2, ↓reduceIte]
      have := ht i (rIdxR K j).val.1 (rIdxR K j).val.2
      omega
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
        ↓reduceIte, Bool.false_eq_true, cost_pure]
      omega
  · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, ↓reduceIte, Bool.false_eq_true,
      cost_pure]
    omega

end LeafCall


/-! ### One XOR lookup -/

namespace XorLk

open _root_.Graded.LeafCall (wd)

/-- **The rank offsets of the registers of a lookup** (`XorLk.Reg L ah al K`): label from `0`,
high address from `hi = L`, low address from `lo`, destination from `dst`, ports from `pa` and
`pb`, low indicators from `ind`, resource from `res`; `w` the table width, `ww = 2 w`. -/
structure RegOff where
  /-- The first high address bit. -/
  hi : ℕ
  /-- The first low address bit. -/
  lo : ℕ
  /-- The first destination bit. -/
  dst : ℕ
  /-- The first wire of the first port. -/
  pa : ℕ
  /-- The first wire of the second port. -/
  pb : ℕ
  /-- The first low indicator. -/
  ind : ℕ
  /-- The first resource wire. -/
  res : ℕ
  /-- The table width. -/
  w : ℕ
  /-- Twice the table width. -/
  ww : ℕ

/-- The offsets of `XorLk.Reg L ah al K`. -/
def regOff (L ah al K : ℕ) : RegOff :=
  ⟨L, L + ah, L + ah + al, L + ah + al + K, L + ah + al + K + wd ah al K,
    L + ah + al + K + wd ah al K + wd ah al K,
    L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al, wd ah al K, wd ah al K + wd ah al K⟩

/-- The offsets, counted. -/
def regOffR (L ah al K : ℕ) : Cnt RegOff := do
  let lo ← addN L ah
  let dst ← addN lo al
  let pa ← addN dst K
  let w ← LeafCall.wdR ah al K
  let pb ← addN pa w
  let ind ← addN pb w
  let p ← pow2C al
  let res ← addN ind p
  let ww ← addN w w
  pure ⟨L, lo, dst, pa, pb, ind, res, w, ww⟩

lemma regOffR_val (L ah al K : ℕ) : (regOffR L ah al K).val = regOff L ah al K := by
  simp [regOffR, regOff, pow2C_val]

section Families

variable {ι : Type*} {L ah al K : ℕ}

/-- The registers of a lookup and their ranks. -/
local notation "rkR" q => ((Rk.rk q : Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K))) : ℕ)

/-- The label bit `i` (rank `i`). -/
def labR (eR : ℕ → Cnt ℕ) (i : ℕ) : Cnt ℕ := eR i
/-- The high address bit `i` (rank `hi + i`). -/
def hiR (o : RegOff) (eR : ℕ → Cnt ℕ) (i : ℕ) : Cnt ℕ := do
  let r ← addN o.hi i
  eR r
/-- The low address bit `i`. -/
def loR (o : RegOff) (eR : ℕ → Cnt ℕ) (i : ℕ) : Cnt ℕ := do
  let r ← addN o.lo i
  eR r
/-- The destination bit `k`. -/
def dstR (o : RegOff) (eR : ℕ → Cnt ℕ) (k : ℕ) : Cnt ℕ := do
  let r ← addN o.dst k
  eR r
/-- The first port wire `t`; also the port wire `t` (`XorLk.Wires.port`) and the high
indicator of the address of rank `t` (`XorLk.Wires.paHi`). -/
def paR (o : RegOff) (eR : ℕ → Cnt ℕ) (t : ℕ) : Cnt ℕ := do
  let r ← addN o.pa t
  eR r
/-- The second port wire `t`; also the copy of the pair of rank `t` (`XorLk.Wires.pbLo`). -/
def pbR (o : RegOff) (eR : ℕ → Cnt ℕ) (t : ℕ) : Cnt ℕ := do
  let r ← addN o.pb t
  eR r
/-- The low indicator of the low address of rank `t`. -/
def indR (o : RegOff) (eR : ℕ → Cnt ℕ) (t : ℕ) : Cnt ℕ := do
  let r ← addN o.ind t
  eR r
/-- The resource wire `k`. -/
def resR (o : RegOff) (eR : ℕ → Cnt ℕ) (k : ℕ) : Cnt ℕ := do
  let r ← addN o.res k
  eR r

variable (W : _root_.Graded.XorLk.Wires ι L ah al K) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
  (heR : ∀ q : _root_.Graded.XorLk.Reg L ah al K, (eR ((Rk.rk q :
    Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K))) : ℕ)).val = f (W.e q))
include heR

lemma labR_val (i : Fin L) : (labR eR i).val = f (W.lab i) := heR (Sum.inl i)

lemma hiR_val (i : Fin ah) : (hiR (regOff L ah al K) eR i).val = f (W.hi i) :=
  heR (Sum.inr (Sum.inl i))

lemma loR_val (i : Fin al) : (loR (regOff L ah al K) eR i).val = f (W.lo i) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inl i)))
  simp only [loR, val_bind, addN_val, regOff]
  rw [show L + ah + (i : ℕ) = L + (ah + i) by omega]
  exact h

lemma dstR_val (k : Fin K) : (dstR (regOff L ah al K) eR k).val = f (W.dst k) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
  simp only [dstR, val_bind, addN_val, regOff]
  rw [show L + ah + al + (k : ℕ) = L + (ah + (al + k)) by omega]
  exact h

lemma paR_val (t : Fin (wd ah al K)) : (paR (regOff L ah al K) eR t).val = f (W.pa t) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))
  simp only [paR, val_bind, addN_val, regOff]
  rw [show L + ah + al + K + (t : ℕ) = L + (ah + (al + (K + t))) by omega]
  exact h

lemma pbR_val (t : Fin (wd ah al K)) : (pbR (regOff L ah al K) eR t).val = f (W.pb t) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))))
  simp only [pbR, val_bind, addN_val, regOff]
  rw [show L + ah + al + K + wd ah al K + (t : ℕ) =
    L + (ah + (al + (K + (wd ah al K + t)))) by omega]
  exact h

lemma indR_val (β : Bits (Fin al)) :
    (indR (regOff L ah al K) eR (Rk.rk β : Fin (Rk.card (Bits (Fin al))))).val =
      f (W.ind β) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))))
  simp only [indR, val_bind, addN_val, regOff]
  rw [show L + ah + al + K + wd ah al K + wd ah al K +
      ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ) =
    L + (ah + (al + (K + (wd ah al K + (wd ah al K +
      ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ)))))) by omega]
  exact h

lemma resR_val (k : Fin (wd ah al K + wd ah al K)) :
    (resR (regOff L ah al K) eR k).val = f (W.res k) := by
  have h := heR (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))))
  simp only [resR, val_bind, addN_val, regOff]
  rw [show L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al + (k : ℕ) =
    L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + k)))))) by omega]
  exact h

lemma portR_val (k : Fin (wd ah al K + wd ah al K)) :
    (paR (regOff L ah al K) eR k).val = f (W.port k) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) k
  · rw [_root_.Graded.XorLk.Wires.port, Fin.append_left]
    exact paR_val W f eR heR t
  · rw [_root_.Graded.XorLk.Wires.port, Fin.append_right]
    have h := pbR_val W f eR heR t
    simp only [paR, pbR, val_bind, addN_val, regOff, Fin.val_natAdd] at h ⊢
    rw [show L + ah + al + K + (wd ah al K + (t : ℕ)) = L + ah + al + K + wd ah al K + t by
      omega]
    exact h

lemma paHiR_val (h : Bits (Fin ah)) :
    (paR (regOff L ah al K) eR (Rk.rk h : Fin (Rk.card (Bits (Fin ah))))).val =
      f (W.paHi h) := by
  have := paR_val W f eR heR (_root_.Graded.LeafCall.hiIx ah al K
    ((_root_.Graded.LeafCall.eIdx ah).symm h))
  exact this

lemma pbLoR_val (p : Bits (Fin al) × Fin K) :
    (pbR (regOff L ah al K) eR (Rk.rk p : Fin (Rk.card (Bits (Fin al) × Fin K)))).val =
      f (W.pbLo p) := by
  have := pbR_val W f eR heR (_root_.Graded.LeafCall.loIx ah al K
    ((_root_.Graded.LeafCall.rIdx al K).symm p))
  exact this

end Families

/-! #### The classical part -/

section Gates

variable {ι : Type*} {L ah al K : ℕ}

local notation "rkR" q => ((Rk.rk q : Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K))) : ℕ)

/-- **The high decoder** (`XorLk.Wires.decHi`): one-hot indicators of the high address on the
first port. -/
def decHiR (o : RegOff) (ah : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  decoderR ah (hiR o eR) (paR o eR)

/-- **The low decoder** (`XorLk.Wires.decLo`). -/
def decLoR (o : RegOff) (al : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) :=
  decoderR al (loR o eR) (indR o eR)

/-- **The copy indices** (`XorLk.Wires.copyIdx`) as pairs of ranks `(rk β, k)`. -/
def copyIdxR (al K : ℕ) : Cnt (List (ℕ × ℕ)) := do
  let bs ← allBitsC al
  flatMapC (fun rb => do
    let ks ← rangeC K
    mapC (fun k => pure (rb, k)) ks) bs

/-- **The controlled copies** (`XorLk.Wires.copies`): `pb_{β,k} ⊕= [j = β] y_k`. -/
def copiesR (o : RegOff) (al K : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let bs ← allBitsC al
  flatMapC (fun rb => do
    let ks ← rangeC K
    flatMapC (fun k => do
      let a ← indR o eR rb
      let b ← dstR o eR k
      let t ← mulC K rb
      let p ← addN k t
      let c ← pbR o eR p
      pure [Gate.toffoli a b c]) ks) bs

/-- **The classical part `R`** (`XorLk.Wires.prepR`): the two decoders and the copies. -/
def prepRR (o : RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let a ← decHiR o ah eR
  let b ← decLoR o al eR
  let c ← copiesR o al K eR
  let l ← appendC a b
  appendC l c

/-- **Hadamards on the destination** (`Circ.hReg W.dst`). -/
def hDstR (o : RegOff) (K : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let ks ← rangeC K
  mapC (fun k => do
    let w ← dstR o eR k
    pure (Gate.h w)) ks

/-- **The gates before the consumption** (`XorLk.Wires.pre`). -/
def preR (o : RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let h ← hDstR o K eR
  let p ← prepRR o ah al K eR
  appendC h p

/-- **The gates after the consumption** (`XorLk.Wires.post`). -/
def postR (o : RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let p ← prepRR o ah al K eR
  let r ← Leaf.reverseC p
  let h ← hDstR o K eR
  appendC r h

/-- **The resource register of the consumption** (`XorLk.Wires.res`, as a wire list). -/
def resListR (o : RegOff) (eR : ℕ → Cnt ℕ) : Cnt (List ℕ) := do
  let ks ← rangeC o.ww
  mapC (resR o eR) ks

/-- **The port register of the consumption** (`XorLk.Wires.port`, as a wire list). -/
def portListR (o : RegOff) (eR : ℕ → Cnt ℕ) : Cnt (List ℕ) := do
  let ks ← rangeC o.ww
  mapC (paR o eR) ks

variable (W : _root_.Graded.XorLk.Wires ι L ah al K) (f : ι → ℕ) (eR : ℕ → Cnt ℕ)
  (heR : ∀ q : _root_.Graded.XorLk.Reg L ah al K, (eR ((Rk.rk q :
    Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K))) : ℕ)).val = f (W.e q))
include heR

theorem decHiR_val : (decHiR (regOff L ah al K) ah eR).val = W.decHi.map (Gate.map f) :=
  decoderR_val f ah W.hi W.paHi _ _ (hiR_val W f eR heR) (paHiR_val W f eR heR)

theorem decLoR_val : (decLoR (regOff L ah al K) al eR).val = W.decLo.map (Gate.map f) :=
  decoderR_val f al W.lo W.ind _ _ (loR_val W f eR heR) (indR_val W f eR heR)

omit heR in
theorem copyIdxR_val : (copyIdxR al K).val =
    (_root_.Graded.XorLk.Wires.copyIdx al K).map fun p =>
      (((Rk.rk p.1 : Fin (Rk.card (Bits (Fin al)))) : ℕ), (p.2 : ℕ)) := by
  simp only [copyIdxR, val_bind, allBitsC_val, flatMapC_val, rangeC_val', mapC_val, val_pure,
    _root_.Graded.XorLk.Wires.copyIdx, List.map_flatMap, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun β _ => ?_
  rw [← RkOrd.map_val_finRange K, List.map_map]
  rfl

theorem copiesR_val : (copiesR (regOff L ah al K) al K eR).val = W.copies.map (Gate.map f) := by
  simp only [copiesR, val_bind, allBitsC_val, flatMapC_val, rangeC_val', mulC_val, addN_val,
    val_pure, _root_.Graded.XorLk.Wires.copies, _root_.Graded.XorLk.Wires.copyIdx,
    List.map_flatMap, List.flatMap_map, List.flatMap_assoc]
  refine List.flatMap_congr fun β _ => ?_
  rw [← RkOrd.map_val_finRange K, List.flatMap_map]
  refine List.flatMap_congr fun k _ => ?_
  have hp : (k : ℕ) + K * ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ) =
      ((Rk.rk ((β, k) : Bits (Fin al) × Fin K) :
        Fin (Rk.card (Bits (Fin al) × Fin K))) : ℕ) := by
    rw [Rk.rk_pair]; rfl
  simp only [hp, indR_val W f eR heR β, dstR_val W f eR heR k,
    pbLoR_val W f eR heR, _root_.Graded.XorLk.Wires.copyBlk, List.map_cons, List.map_nil,
    Gate.map]

theorem prepRR_val : (prepRR (regOff L ah al K) ah al K eR).val = W.prepR.map (Gate.map f) := by
  simp only [prepRR, val_bind, appendC_val, decHiR_val W f eR heR, decLoR_val W f eR heR,
    copiesR_val W f eR heR, _root_.Graded.XorLk.Wires.prepR, List.map_append]

theorem hDstR_val : (hDstR (regOff L ah al K) K eR).val = (Circ.hReg W.dst).map (Gate.map f) := by
  simp only [hDstR, val_bind, rangeC_val', mapC_val, val_pure, Circ.hReg, Circ.hLayer,
    List.map_map]
  rw [← RkOrd.map_val_finRange K, List.map_map, List.ofFn_eq_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, dstR_val W f eR heR k, Gate.map]

theorem preR_val : (preR (regOff L ah al K) ah al K eR).val = W.pre.map (Gate.map f) := by
  simp only [preR, val_bind, appendC_val, hDstR_val W f eR heR, prepRR_val W f eR heR,
    _root_.Graded.XorLk.Wires.pre, List.map_append]

theorem postR_val : (postR (regOff L ah al K) ah al K eR).val = W.post.map (Gate.map f) := by
  simp only [postR, val_bind, appendC_val, Leaf.reverseC_val, hDstR_val W f eR heR,
    prepRR_val W f eR heR, _root_.Graded.XorLk.Wires.post, List.map_append, List.map_reverse]

theorem resListR_val : (resListR (regOff L ah al K) eR).val = (List.ofFn W.res).map f := by
  simp only [resListR, val_bind, rangeC_val', mapC_val]
  rw [show (regOff L ah al K).ww = wd ah al K + wd ah al K from rfl,
    ← RkOrd.map_val_finRange, List.map_map, List.ofFn_eq_map, List.map_map]
  exact List.map_congr_left fun k _ => resR_val W f eR heR k

theorem portListR_val : (portListR (regOff L ah al K) eR).val = (List.ofFn W.port).map f := by
  simp only [portListR, val_bind, rangeC_val', mapC_val]
  rw [show (regOff L ah al K).ww = wd ah al K + wd ah al K from rfl,
    ← RkOrd.map_val_finRange, List.map_map, List.ofFn_eq_map, List.map_map]
  exact List.map_congr_left fun k _ => portR_val W f eR heR k

end Gates

/-! #### The tables of the consumption -/

section Tables

variable {L ah al K : ℕ}

/-- **The table of a label in `ZMod 2`** (`XorLk.Wires.tabZ`), from the counted bits `fR` of the
lookup function on ranks (label, high address, low address, bit). -/
def tabZR (fR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (x h β k : ℕ) : Cnt Bool := fR x h β k

/-- **The padded matrix `F_x`** (`XorLk.Wires.lkF`), entrywise. -/
def lkFR (P2h P2lK K : ℕ) (fR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (x i j : ℕ) : Cnt Bool :=
  LeafCall.tableMatFR P2h P2lK K (tabZR fR x) i j

/-- **The matrix of the phase state** (`XorLk.Wires.lkQ = blockQ F_x`), entrywise: `F_x` in the
upper right block of the `2w × 2w` matrix. -/
def lkQR (w P2h P2lK K : ℕ) (fR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (x i j : ℕ) : Cnt Bool := do
  let c₁ ← ltC i w
  if c₁ then do
    let c₂ ← ltC j w
    if c₂ then pure false else do
      let j' ← subC j w
      lkFR P2h P2lK K fR x i j'
  else pure false

variable (fb : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
  (fR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
  (hf : ∀ x h β (k : Fin K), (fR (Rk.rk x : Fin (Rk.card (Bits (Fin L))))
    (Rk.rk h : Fin (Rk.card (Bits (Fin ah)))) (Rk.rk β : Fin (Rk.card (Bits (Fin al)))) k).val =
      fb x h β k)
include hf

theorem tabZR_val (x : Bits (Fin L)) (h : Bits (Fin ah)) (β : Bits (Fin al)) (k : Fin K) :
    bv (tabZR fR (Rk.rk x : Fin (Rk.card (Bits (Fin L))))
      (Rk.rk h : Fin (Rk.card (Bits (Fin ah)))) (Rk.rk β : Fin (Rk.card (Bits (Fin al)))) k).val =
      _root_.Graded.XorLk.Wires.tabZ fb x h β k := by
  rw [tabZR, hf]; rfl

theorem lkFR_val (x : Bits (Fin L)) (i j : Fin (wd ah al K)) :
    bv (lkFR (2 ^ ah) (2 ^ al * K) K fR (Rk.rk x : Fin (Rk.card (Bits (Fin L)))) i j).val =
      _root_.Graded.XorLk.Wires.lkF fb x i j := by
  rw [lkFR, _root_.Graded.XorLk.Wires.lkF]
  exact LeafCall.tableMatFR_val _ _ (fun h β k => tabZR_val fb fR hf x h β k) i j

theorem lkQR_val (x : Bits (Fin L)) (i j : Fin (wd ah al K + wd ah al K)) :
    bv (lkQR (wd ah al K) (2 ^ ah) (2 ^ al * K) K fR
      (Rk.rk x : Fin (Rk.card (Bits (Fin L)))) i j).val =
      _root_.Graded.XorLk.Wires.lkQ fb x i j := by
  rw [_root_.Graded.XorLk.Wires.lkQ, Parity.blockQ, Matrix.of_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [Fin.addCases_left]
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · rw [Fin.addCases_left]
      have h1 : decide ((a : ℕ) < wd ah al K) = true := decide_eq_true a.isLt
      have h2 : decide ((b : ℕ) < wd ah al K) = true := decide_eq_true b.isLt
      simp only [lkQR, val_bind, ltC_val, Fin.val_castAdd, h1, h2, ↓reduceIte, val_pure]
      rfl
    · rw [Fin.addCases_right]
      have h1 : decide ((a : ℕ) < wd ah al K) = true := decide_eq_true a.isLt
      have h2 : decide (wd ah al K + (b : ℕ) < wd ah al K) = false := decide_eq_false (by omega)
      simp only [lkQR, val_bind, ltC_val, Fin.val_castAdd, Fin.val_natAdd, h1, h2, ↓reduceIte,
        Bool.false_eq_true, subC_val, Nat.add_sub_cancel_left]
      exact lkFR_val fb fR hf x a b
  · rw [Fin.addCases_right]
    have h1 : decide (wd ah al K + (a : ℕ) < wd ah al K) = false := decide_eq_false (by omega)
    simp only [lkQR, val_bind, ltC_val, Fin.val_natAdd, h1, Bool.false_eq_true, ↓reduceIte,
      val_pure]
    rfl

end Tables

end XorLk


/-! ### The selected leaf call -/

namespace SelLeaf

open _root_.Graded.LeafCall (wd)

section Ranks

variable {bexp m K L ah al : ℕ} {C : Type} [Rk C]

/-- The wires of the call and their ranks. -/
local notation "rkS" v =>
  ((Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C))) : ℕ)

/-- **The interpreter's wires keep their ranks in the call** (`SelLeaf.gI`). -/
lemma rk_gI (v : _root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) :
    (rkS (_root_.Graded.SelLeaf.gI v)) = (Rk.rk v : Fin (Rk.card
      (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)))) := rfl

/-- **The correction workspace** (`SelLeaf.cW c`) has rank `NP + rk c`, `NP` the number of the
interpreter's wires. -/
def cWR (NP r : ℕ) : Cnt ℕ := addN NP r

lemma cWR_val (c : C) :
    (cWR (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)))
      (Rk.rk c : Fin (Rk.card C))).val = rkS (_root_.Graded.SelLeaf.cW c) := rfl

/-- **The label** (`SelLeaf.labW i`) has rank `S0 + i`, `S0` the number of the interpreter's
wires and the workspace. -/
def labWR (S0 i : ℕ) : Cnt ℕ := addN S0 i

lemma labWR_val (i : Fin L) :
    (labWR (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕
      C)) i).val = rkS (_root_.Graded.SelLeaf.labW i) := rfl

/-- **The placement of the lookup registers** (`SelLeaf.eLk b`) on ranks: label and address
after the interpreter and the workspace (`S0 + r`), the destination on the program register
(`2 + k`), the ports, indicators and resource after them (`S0 + r − K`), the second resource
after the first (`+ 2w`). -/
def eLkR (b : Bool) (o : XorLk.RegOff) (K S0 : ℕ) (r : ℕ) : Cnt ℕ := do
  let c₁ ← ltC r o.dst
  if c₁ then addN S0 r else do
    let c₂ ← ltC r o.pa
    if c₂ then do
      let j ← subC r o.dst
      addN 2 j
    else do
      let r' ← subC r K
      let s ← addN S0 r'
      if b then do
        let c₃ ← ltC r o.res
        if c₃ then pure s else addN s o.ww
      else pure s

theorem eLkR_val (b : Bool) (q : _root_.Graded.XorLk.Reg L ah al K) :
    (eLkR b (XorLk.regOff L ah al K) K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C))
      (Rk.rk q : Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K)))).val =
      rkS (_root_.Graded.SelLeaf.eLk (C := C) (bexp := bexp) (m := m) b q) := by
  set S0 := Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕
    C) with hS0
  have hp2 : 0 < 2 ^ al := Nat.two_pow_pos al
  rcases q with i | i | i | k | t | t | β | k
  · have r : ((Rk.rk (Sum.inl i : _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) = i := rfl
    rw [r]
    have h1 : decide ((i : ℕ) < L + ah + al) = true := decide_eq_true (by omega)
    simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, ↓reduceIte, addN_val]
    rfl
  · have r : ((Rk.rk (Sum.inr (Sum.inl i) : _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) =
      L + i := rfl
    rw [r]
    have h1 : decide (L + (i : ℕ) < L + ah + al) = true := decide_eq_true (by omega)
    simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, ↓reduceIte, addN_val]
    rfl
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inl i)) : _root_.Graded.XorLk.Reg L ah al K) :
      Fin _) : ℕ) = L + (ah + i) := rfl
    rw [r]
    have h1 : decide (L + (ah + (i : ℕ)) < L + ah + al) = true := decide_eq_true (by omega)
    simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, ↓reduceIte, addN_val]
    rfl
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) :
      _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) = L + (ah + (al + k)) := rfl
    rw [r]
    have h1 : decide (L + (ah + (al + (k : ℕ))) < L + ah + al) = false := decide_eq_false (by omega)
    have h2 : decide (L + (ah + (al + (k : ℕ))) < L + ah + al + K) = true :=
      decide_eq_true (by omega)
    simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, Bool.false_eq_true, ↓reduceIte,
      subC_val, addN_val]
    show 2 + (L + (ah + (al + (k : ℕ))) - (L + ah + al)) = 2 + k
    omega
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) :
      _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) = L + (ah + (al + (K + t))) := rfl
    rw [r]
    have h1 : decide (L + (ah + (al + (K + (t : ℕ)))) < L + ah + al) = false :=
      decide_eq_false (by omega)
    have h2 : decide (L + (ah + (al + (K + (t : ℕ)))) < L + ah + al + K) = false :=
      decide_eq_false (by omega)
    have h3 : decide (L + (ah + (al + (K + (t : ℕ)))) <
        L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al) = true := decide_eq_true (by omega)
    cases b <;> simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, h3, Bool.false_eq_true,
      ↓reduceIte, subC_val, addN_val, val_pure] <;>
    · show S0 + (L + (ah + (al + (K + (t : ℕ)))) - K) = S0 + (L + (ah + (al + t)))
      omega
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) :
      _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) =
        L + (ah + (al + (K + (wd ah al K + t)))) := rfl
    rw [r]
    have h1 : decide (L + (ah + (al + (K + (wd ah al K + (t : ℕ))))) < L + ah + al) = false :=
      decide_eq_false (by omega)
    have h2 : decide (L + (ah + (al + (K + (wd ah al K + (t : ℕ))))) < L + ah + al + K) = false :=
      decide_eq_false (by omega)
    have h3 : decide (L + (ah + (al + (K + (wd ah al K + (t : ℕ))))) <
        L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al) = true := decide_eq_true (by omega)
    cases b <;> simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, h3, Bool.false_eq_true,
      ↓reduceIte, subC_val, addN_val, val_pure] <;>
    · show S0 + (L + (ah + (al + (K + (wd ah al K + (t : ℕ))))) - K) =
        S0 + (L + (ah + (al + (wd ah al K + t))))
      omega
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl β)))))) :
      _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) =
        L + (ah + (al + (K + (wd ah al K + (wd ah al K +
          (Rk.rk β : Fin (Rk.card (Bits (Fin al))))))))) := rfl
    rw [r]
    have hb := (Rk.rk β : Fin (Rk.card (Bits (Fin al)))).isLt
    have hc : Rk.card (Bits (Fin al)) = 2 ^ al := rfl
    have h1 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K +
        ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ)))))) < L + ah + al) = false :=
      decide_eq_false (by omega)
    have h2 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K +
        ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ)))))) < L + ah + al + K) = false :=
      decide_eq_false (by omega)
    have h3 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K +
        ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ)))))) <
        L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al) = true := decide_eq_true (by omega)
    cases b <;> simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, h3, Bool.false_eq_true,
      ↓reduceIte, subC_val, addN_val, val_pure] <;>
    · show S0 + (L + (ah + (al + (K + (wd ah al K + (wd ah al K +
          ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ)))))) - K) =
        S0 + (L + (ah + (al + (wd ah al K + (wd ah al K +
          ((Rk.rk β : Fin (Rk.card (Bits (Fin al)))) : ℕ))))))
      omega
  · have r : ((Rk.rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))) :
      _root_.Graded.XorLk.Reg L ah al K) : Fin _) : ℕ) =
        L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + k)))))) := rfl
    rw [r]
    have h1 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        L + ah + al) = false := decide_eq_false (by omega)
    have h2 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        L + ah + al + K) = false := decide_eq_false (by omega)
    have h3 : decide (L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) <
        L + ah + al + K + wd ah al K + wd ah al K + 2 ^ al) = false := decide_eq_false (by omega)
    cases b
    · simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, Bool.false_eq_true,
        ↓reduceIte, subC_val, addN_val]
      show S0 + (L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) - K) =
        S0 + (L + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al + k))))))
      omega
    · simp only [eLkR, XorLk.regOff, val_bind, ltC_val, h1, h2, h3, Bool.false_eq_true,
        ↓reduceIte, subC_val, addN_val]
      show S0 + (L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (k : ℕ))))))) - K) +
          (wd ah al K + wd ah al K) =
        S0 + (L + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
          (wd ah al K + wd ah al K + k)))))))
      omega

end Ranks

/-! #### The interpreter and the call -/

section Call

variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C] [Rk C]

/-- **The interpreter on the call's wires** (`SelLeaf.cI (Micro.decPB B bexp m K)`): the leaf
circuit, its wires keeping their ranks. -/
def cIR (B bexp m K : ℕ) (sR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := Micro.leafCircR B bexp m K sR

set_option synthInstance.maxSize 2048 in
/-- The gate list of the interpreter on the call's wires. -/
noncomputable def cIList (P : _root_.Graded.BProg (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp)) : List (Gate (_root_.Graded.SelLeaf.SW bexp m K L ah al C)) :=
  (((_root_.Graded.Micro.leafG P).flatMap Gate.legal).map
    (Gate.map _root_.Graded.Micro.outX)).map (Gate.map _root_.Graded.SelLeaf.gI)

set_option synthInstance.maxSize 2048 in
omit [Fintype C] [DecidableEq C] [Rk C] in
/-- **The interpreter on the call's wires has no measurement.** -/
lemma cI_eq_ofList (P : _root_.Graded.BProg (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp)) :
    (_root_.Graded.SelLeaf.cI P : Circ (_root_.Graded.SelLeaf.SW bexp m K L ah al C)) =
      Circ.ofList (cIList P) := by
  rw [_root_.Graded.SelLeaf.cI, Micro.leafCirc_eq_ofList, Circ.map_ofList, cIList]

set_option synthInstance.maxSize 2048 in
/-- **The interpreter on the call's wires, relabelled by an injective numbering.** -/
theorem cIR_val (B : ℕ) (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ)
    (hf : Function.Injective f) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) :
    (cIR B bexp m K sR).val = (cIList (_root_.Graded.Micro.decPB B bexp m K)).map (Gate.map f) := by
  have hp : ∀ v : _root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K),
      (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
        Fin (_root_.Graded.Micro.tL bexp m K))))).val = (f ∘ _root_.Graded.SelLeaf.gI) v := by
    intro v
    rw [← rk_gI (C := C) (L := L) (ah := ah) (al := al), hs]
    rfl
  have hfg : Function.Injective (f ∘ _root_.Graded.SelLeaf.gI (bexp := bexp) (m := m) (K := K)
      (L := L) (ah := ah) (al := al) (C := C)) := hf.comp _root_.Graded.SelLeaf.gI_injective
  rw [cIList, Leaf.map_map_gates, Leaf.map_map_gates, cIR, Micro.leafCircR, val_bind,
    Micro.leafGR_val B _ sR hp, Leaf.legalListR_val _ (hfg.comp _root_.Graded.Micro.outX_injective)]

set_option synthInstance.maxSize 2048 in
omit [Rk C] in
/-- **The selected call is gates, a consumption, gates, a consumption, gates**: the first
lookup's `pre`, its consumption, its `post` followed by the interpreter and the second lookup's
`pre`, the second consumption, the second lookup's `post`. -/
theorem call_eq (P : _root_.Graded.BProg (Fin (K + m)) (_root_.Graded.Micro.nD bexp m K)
    (_root_.Graded.Micro.DecO bexp))
    (corr₁ corr₂ : Bits (Fin (wd ah al K + wd ah al K)) →
      List (Gate (_root_.Graded.SelLeaf.SW bexp m K L ah al C))) :
    _root_.Graded.SelLeaf.call P corr₁ corr₂ =
      (Circ.ofList (_root_.Graded.SelLeaf.W false).pre).seq
        ((Circ.feedWith (_root_.Graded.SelLeaf.W false).res (_root_.Graded.SelLeaf.W false).port
          corr₁).seq
        ((Circ.ofList ((_root_.Graded.SelLeaf.W false).post ++ cIList P ++
          (_root_.Graded.SelLeaf.W true).pre)).seq
        ((Circ.feedWith (_root_.Graded.SelLeaf.W true).res (_root_.Graded.SelLeaf.W true).port
          corr₂).seq
        (Circ.ofList (_root_.Graded.SelLeaf.W true).post)))) := by
  rw [_root_.Graded.SelLeaf.call, cI_eq_ofList, _root_.Graded.XorLk.Wires.circ,
    _root_.Graded.XorLk.Wires.circ, Circ.ofList_append, Circ.ofList_append]
  simp only [Circ.seq_assoc]

/-- **The gates between the two consumptions** on wire numbers: the first lookup's `post`, the
interpreter, the second lookup's `pre`. -/
def callMidR (B bexp m K L ah al : ℕ) (S0 : ℕ) (sR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let o ← XorLk.regOffR L ah al K
  let p₁ ← XorLk.postR o ah al K (Micro.thenR (eLkR false o K S0) sR)
  let c ← cIR B bexp m K sR
  let q₂ ← XorLk.preR o ah al K (Micro.thenR (eLkR true o K S0) sR)
  let l ← appendC p₁ c
  appendC l q₂

lemma heLk (b : Bool) (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) (q : _root_.Graded.XorLk.Reg L ah al K) :
    (Micro.thenR (eLkR b (XorLk.regOff L ah al K) K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C)))
      sR (Rk.rk q : Fin (Rk.card (_root_.Graded.XorLk.Reg L ah al K)))).val =
      f ((_root_.Graded.SelLeaf.W (C := C) (bexp := bexp) (m := m) b).e q) := by
  simp only [Micro.thenR, val_bind]
  rw [eLkR_val b q, hs]
  rfl

theorem callMidR_val (B : ℕ) (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ)
    (hf : Function.Injective f) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) :
    (callMidR B bexp m K L ah al
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C))
      sR).val =
      ((_root_.Graded.SelLeaf.W false).post ++ cIList (_root_.Graded.Micro.decPB B bexp m K) ++
        (_root_.Graded.SelLeaf.W true).pre).map (Gate.map f) := by
  simp only [callMidR, val_bind, XorLk.regOffR_val, appendC_val, List.map_append]
  rw [XorLk.postR_val _ f _ (heLk false f sR hs), XorLk.preR_val _ f _ (heLk true f sR hs),
    cIR_val B f hf sR hs]

/-- The gates before the first consumption (`(SelLeaf.W false).pre`) on wire numbers. -/
def callPreR (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let o ← XorLk.regOffR L ah al K
  XorLk.preR o ah al K (Micro.thenR (eLkR false o K S0) sR)

/-- The gates after the second consumption (`(SelLeaf.W true).post`) on wire numbers. -/
def callPostR (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let o ← XorLk.regOffR L ah al K
  XorLk.postR o ah al K (Micro.thenR (eLkR true o K S0) sR)

/-- The registers of the consumption of lookup `b` (resource, port) on wire numbers. -/
def callRegsR (b : Bool) (L ah al K S0 : ℕ) (sR : ℕ → Cnt ℕ) : Cnt (List ℕ × List ℕ) := do
  let o ← XorLk.regOffR L ah al K
  let r ← XorLk.resListR o (Micro.thenR (eLkR b o K S0) sR)
  let p ← XorLk.portListR o (Micro.thenR (eLkR b o K S0) sR)
  pure (r, p)

theorem callPreR_val (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) :
    (callPreR L ah al K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C))
      sR).val = (_root_.Graded.SelLeaf.W (C := C) (bexp := bexp) (m := m) false).pre.map
        (Gate.map f) := by
  simp only [callPreR, val_bind, XorLk.regOffR_val]
  exact XorLk.preR_val _ f _ (heLk false f sR hs)

theorem callPostR_val (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ) (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) :
    (callPostR L ah al K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C))
      sR).val = (_root_.Graded.SelLeaf.W (C := C) (bexp := bexp) (m := m) true).post.map
        (Gate.map f) := by
  simp only [callPostR, val_bind, XorLk.regOffR_val]
  exact XorLk.postR_val _ f _ (heLk true f sR hs)

theorem callRegsR_val (b : Bool) (f : _root_.Graded.SelLeaf.SW bexp m K L ah al C → ℕ)
    (sR : ℕ → Cnt ℕ)
    (hs : ∀ v, (sR (Rk.rk v : Fin (Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)))).val =
      f v) :
    (callRegsR b L ah al K
      (Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C))
      sR).val =
      ((List.ofFn (_root_.Graded.SelLeaf.W (C := C) (bexp := bexp) (m := m) b).res).map f,
        (List.ofFn (_root_.Graded.SelLeaf.W (C := C) (bexp := bexp) (m := m) b).port).map f) := by
  simp only [callRegsR, val_bind, XorLk.regOffR_val, val_pure]
  rw [XorLk.resListR_val _ f _ (heLk b f sR hs), XorLk.portListR_val _ f _ (heLk b f sR hs)]

end Call

end SelLeaf

end Gen

end Graded
