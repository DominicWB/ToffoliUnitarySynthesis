import GradedSynthesis.Algo.TradeBatch
import GradedSynthesis.Gen.BasicAmp

/-!
# The numbering of the wires of the batched selection (Proposition E.1)

The description of the batched circuit (`Gen/BatchGen.lean`) reuses, for every batch, the
description of the root selection of the binary selection (`Gen/BinSelGen.lean`), whose wires are
numbered by the ranks of the selector's own wires: modes, label, data and work, temporaries. All
batches use the same wires (the label bits below `b`, the data and work wires, the shared
temporaries, and as modes the masked mode bits of the lowest level), so one numbering of the wires
of the whole circuit agrees with these ranks on every batch. Here it is defined and shown
injective.

* `tmpN`, **`nuB nl nR J L`**: the numbering of the wires of the batch tree of depth `J` over `L`
  label bits (batch width `b = L − J`, `nl = 2 + b + nR + t0` the number of a batch's wires):
  the wires of a batch keep their ranks in the batch; the persistent mode bits, the high label
  bits and the masked mode bits of the levels above the lowest get the numbers `nl + 3 j + c`
  of their level `j`;
* `nuB_zero`: at depth zero it is the rank; **`nuB_child`**: it is compatible with the doubled
  selection (`Batch.fH`), so the two halves of a vertex are numbered as subtrees;
  `nuB_mask_mu`, `nuB_mask_top`, `nuB_mask_qm`: the numbers of the five wires of the masks of a
  vertex;
* `θf q w k b J t nl`, **`θf_injective`**: the numbering of the wires of the amplified word
  (`Amp.GW`) by their ranks: on the wires of the selection it is `nuB` (`θf_fSel`), on the
  other wires `nl + 3 J + r`; it is injective;
* `θR`, `θR_val`, `θR_cost_le`: its counted computation on the ranks, of cost at most `40 cB Z`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BatchD

open Exec Graded.Batch

/-! ### The numbering of the batch tree -/

/-- The number of the temporary `s` of the batch tree of depth `J` with batch width `b`: the
masked mode bits of the levels above the lowest (`s < 2 J − 2`), the masked mode bits of the lowest
level, which are the mode bits of every batch (`2 J − 2 ≤ s < 2 J`), and the temporaries of the
batches. -/
def tmpN (nl nR J b s : ℕ) : ℕ :=
  if s < 2 * J then
    (if s + 2 < 2 * J then nl + 3 * (J - 2 - s / 2) + s % 2 else s + 2 - 2 * J)
  else 2 + b + nR + (s - 2 * J)

section Nu

variable {R : Type} [Rk R] {T : ℕ}

/-- **The numbering of the wires of the batch tree** of depth `J` over `L` label bits, the
batch width being `L − J`: the wires of a batch keep their ranks in the batch, the other wires
get numbers from `nl` on. -/
def nuB (nl nR J L : ℕ) : PS L R ⊕ Fin T → ℕ
  | Sum.inl (Sum.inl j) => if J = 0 then j else nl + 3 * (J - 1) + j
  | Sum.inl (Sum.inr (Sum.inl i)) => if (i : ℕ) < L - J then 2 + i else nl + 3 * (i - (L - J)) + 2
  | Sum.inl (Sum.inr (Sum.inr r)) => 2 + (L - J) + (Rk.rk r : ℕ)
  | Sum.inr s => tmpN nl nR J (L - J) s

/-- **At depth zero the numbering is the rank.** -/
lemma nuB_zero (nl L : ℕ) (v : PS L R ⊕ Fin T) :
    nuB nl (Rk.card R) 0 L v = ((Rk.rk v : Fin (Rk.card (PS L R ⊕ Fin T))) : ℕ) := by
  rcases v with (j | i | r) | s
  · simp [nuB]
  · simp [nuB]
  · simp only [nuB, Nat.sub_zero, Rk.rk_inl, Rk.rk_inr, Rk.card_fin]
    omega
  · simp only [nuB, tmpN, Nat.mul_zero, Nat.not_lt_zero, if_false, Nat.sub_zero, Rk.rk_inr,
      Rk.card_sum, Rk.card_fin, Rk.rk_fin]
    omega

end Nu

section Child

variable {R : Type} [Fintype R] [DecidableEq R] [Rk R] {t : ℕ}

/-- **The numbering is compatible with the doubled selection**: a wire of a half of a vertex at
depth `J + 1` gets the number it has in the subtree of depth `J`. -/
lemma nuB_child (nl nR J L : ℕ) (v : PS L R ⊕ Fin t) :
    nuB nl nR (J + 1) (L + 1) (Sum.map id finSumFinEquiv (fH v)) = nuB nl nR J L v := by
  have e : L + 1 - (J + 1) = L - J := by omega
  rcases v with (j | i | r) | s
  · have hj : (j : ℕ) < 2 := j.isLt
    simp only [fH, iM, hS, Sum.elim_inl, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_left,
      Fin.val_castAdd, nuB, tmpN, e]
    by_cases hJ : J = 0
    · subst hJ
      simp only [if_true]
      rw [if_pos (by omega), if_neg (by omega)]
      omega
    · rw [if_neg hJ, if_pos (by omega), if_pos (by omega)]
      have : (j : ℕ) / 2 = 0 := by omega
      have : (j : ℕ) % 2 = j := by omega
      omega
  · simp only [fH, iM, hS, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, id, nuB,
      Fin.val_castSucc, e]
  · simp only [fH, iM, hS, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, id, nuB, e]
  · simp only [fH, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, nuB,
      tmpN, e]
    by_cases h1 : (s : ℕ) < 2 * J
    · rw [if_pos (by omega), if_pos h1]
      by_cases h2 : (s : ℕ) + 2 < 2 * J
      · rw [if_pos (by omega), if_pos h2]
        have : (2 + (s : ℕ)) / 2 = s / 2 + 1 := by omega
        have : (2 + (s : ℕ)) % 2 = s % 2 := by omega
        omega
      · rw [if_neg (by omega), if_neg h2]
        omega
    · rw [if_neg (by omega), if_neg h1]
      omega

/-- The number of a persistent mode bit of a vertex at depth `J + 1`: `nl + 3 J + j`. -/
lemma nuB_mask_mu (nl nR J L : ℕ) (j : Fin 2) :
    nuB nl nR (J + 1) (L + 1)
        (Sum.map id finSumFinEquiv (iM (t := t) (qmu (L := L) (R := R) j))) =
      nl + 3 * J + j := by
  simp only [iM, qmu, Sum.elim_inl, Sum.map_inl, id, nuB, Nat.add_one_ne_zero, if_false,
    Nat.add_sub_cancel]

/-- The number of the top label bit of a vertex at depth `J + 1`: `nl + 3 J + 2`. -/
lemma nuB_mask_top (nl nR J L : ℕ) (h : J ≤ L) :
    nuB nl nR (J + 1) (L + 1) (Sum.map id finSumFinEquiv (iM (t := t) (qtop (L := L) (R := R)))) =
      nl + 3 * J + 2 := by
  simp only [iM, qtop, Sum.elim_inl, Sum.map_inl, id, nuB, Fin.val_last]
  rw [if_neg (by omega)]
  omega

/-- The number of a masked mode bit of a vertex at depth `J + 1`: the mode bit `j` of the
batches when `J = 0`, `nl + 3 (J − 1) + j` otherwise. -/
lemma nuB_mask_qm (nl nR J L : ℕ) (j : Fin 2) :
    nuB nl nR (J + 1) (L + 1) (Sum.map id finSumFinEquiv (iM (t := t) (qm (L := L) (R := R) j))) =
      if J = 0 then (j : ℕ) else nl + 3 * (J - 1) + j := by
  have hj : (j : ℕ) < 2 := j.isLt
  simp only [iM, qm, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_left, Fin.val_castAdd, nuB,
    tmpN]
  rw [if_pos (by omega)]
  by_cases hJ : J = 0
  · subst hJ
    rw [if_neg (by omega), if_pos rfl]
    omega
  · rw [if_pos (by omega), if_neg hJ]
    have : (j : ℕ) / 2 = 0 := by omega
    have : (j : ℕ) % 2 = j := by omega
    omega

end Child

/-! ### The numbering of the amplified word -/

/-- The number of index bit `i` (label bit `i + 1`): its rank in a batch for `i + 1 < b`, the
number `nl + 3 (i + 1 − b) + 2` of its level otherwise. -/
def idxN (b nl i : ℕ) : ℕ := if i + 1 < b then 3 + i else nl + 3 * (i + 1 - b) + 2

/-- The number of mode bit `m`: its rank in a batch for `J = 0`, otherwise the number
`nl + 3 (J − 1) + m = hi − 3 + m` of the top level (`hi = nl + 3 J`). -/
def modeN (J hi m : ℕ) : ℕ := if J < 1 then m else hi - 3 + m

/-- **The numbering of the wires of the amplified word** by their ranks `r` (`Amp.GW` with `q`
data wires, `w` work wires, `k` index bits and `t` temporaries of the selection): data and work
wires, the index bits and the first coin (the label bits), the mode bits and the temporaries of
the selection as in `nuB`, every other wire `nl + 3 J + r`. -/
def θf (q w k b J t nl r : ℕ) : ℕ :=
  if r < q + w then 2 + b + r
  else if r < q + w + k then idxN b nl (r - (q + w))
  else if r < q + w + k + 1 then 2
  else if r < q + w + k + 2 then nl + 3 * J + r
  else if r < q + w + k + 4 then modeN J (nl + 3 * J) (r - (q + w + k + 2))
  else if r < q + w + k + 5 then nl + 3 * J + r
  else if r < q + w + k + 5 + t then tmpN nl (q + w) J b (r - (q + w + k + 5))
  else nl + 3 * J + r

/-- The value of the numbering in each region of ranks. -/
theorem θf_reg (q w k b J t nl r : ℕ) :
    (r < q + w ∧ θf q w k b J t nl r = 2 + b + r) ∨
    (q + w ≤ r ∧ r < q + w + k ∧ r - (q + w) + 1 < b ∧
      θf q w k b J t nl r = 3 + (r - (q + w))) ∨
    (q + w ≤ r ∧ r < q + w + k ∧ b ≤ r - (q + w) + 1 ∧
      θf q w k b J t nl r = nl + 3 * (r - (q + w) + 1 - b) + 2) ∨
    (r = q + w + k ∧ θf q w k b J t nl r = 2) ∨
    ((r = q + w + k + 1 ∨ r = q + w + k + 4 ∨ q + w + k + 5 + t ≤ r) ∧
      θf q w k b J t nl r = nl + 3 * J + r) ∨
    (q + w + k + 2 ≤ r ∧ r < q + w + k + 4 ∧ J < 1 ∧
      θf q w k b J t nl r = r - (q + w + k + 2)) ∨
    (q + w + k + 2 ≤ r ∧ r < q + w + k + 4 ∧ 1 ≤ J ∧
      θf q w k b J t nl r = nl + 3 * J - 3 + (r - (q + w + k + 2))) ∨
    (q + w + k + 5 ≤ r ∧ r < q + w + k + 5 + t ∧ r - (q + w + k + 5) + 2 < 2 * J ∧
      θf q w k b J t nl r = nl + 3 * (J - 2 - (r - (q + w + k + 5)) / 2) +
        (r - (q + w + k + 5)) % 2) ∨
    (q + w + k + 5 ≤ r ∧ r < q + w + k + 5 + t ∧ r - (q + w + k + 5) < 2 * J ∧
      2 * J ≤ r - (q + w + k + 5) + 2 ∧
      θf q w k b J t nl r = r - (q + w + k + 5) + 2 - 2 * J) ∨
    (q + w + k + 5 ≤ r ∧ r < q + w + k + 5 + t ∧ 2 * J ≤ r - (q + w + k + 5) ∧
      θf q w k b J t nl r = 2 + b + (q + w) + (r - (q + w + k + 5) - 2 * J)) := by
  unfold θf
  by_cases h1 : r < q + w
  · exact Or.inl ⟨h1, if_pos h1⟩
  rw [if_neg h1]
  by_cases h2 : r < q + w + k
  · rw [if_pos h2]
    unfold idxN
    by_cases h3 : r - (q + w) + 1 < b
    · exact Or.inr (Or.inl ⟨by omega, h2, h3, if_pos h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2, by omega, if_neg h3⟩))
  rw [if_neg h2]
  by_cases h3 : r < q + w + k + 1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, if_pos h3⟩)))
  rw [if_neg h3]
  by_cases h4 : r < q + w + k + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), if_pos h4⟩))))
  rw [if_neg h4]
  by_cases h5 : r < q + w + k + 4
  · rw [if_pos h5]
    unfold modeN
    by_cases hJ : J < 1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h5, hJ, if_pos hJ⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by omega, h5, by omega, if_neg hJ⟩))))))
  rw [if_neg h5]
  by_cases h6 : r < q + w + k + 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Or.inr (Or.inl (by omega)), if_pos h6⟩))))
  rw [if_neg h6]
  by_cases h7 : r < q + w + k + 5 + t
  · rw [if_pos h7]
    unfold tmpN
    by_cases h8 : r - (q + w + k + 5) < 2 * J
    · rw [if_pos h8]
      by_cases h9 : r - (q + w + k + 5) + 2 < 2 * J
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, h7, h9, if_pos h9⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by omega, h7, h8, by omega, if_neg h9⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega, h7, by omega, if_neg h8⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr (by omega)), if_neg h7⟩))))

set_option maxHeartbeats 1000000 in
/-- **The numbering of the amplified word is injective**, for a batch width `b ≥ 1` with
`b + J = k + 1`, `t = 2 J + t₀` temporaries and `nl = 2 + b + q + w + t₀`. -/
theorem θf_injective {q w k b J t nl t₀ : ℕ} (hb : 1 ≤ b) (hk : b + J = k + 1)
    (ht : t = 2 * J + t₀) (hnl : nl = 2 + b + (q + w) + t₀) {r r' : ℕ}
    (h : θf q w k b J t nl r = θf q w k b J t nl r') : r = r' := by
  rcases θf_reg q w k b J t nl r with ⟨a1, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, e⟩ |
      ⟨a1, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, a4, e⟩ |
      ⟨a1, a2, a3, e⟩ <;>
    rcases θf_reg q w k b J t nl r' with ⟨b1, e'⟩ | ⟨b1, b2, b3, e'⟩ | ⟨b1, b2, b3, e'⟩ |
      ⟨b1, e'⟩ | ⟨b1, e'⟩ | ⟨b1, b2, b3, e'⟩ | ⟨b1, b2, b3, e'⟩ | ⟨b1, b2, b3, e'⟩ |
      ⟨b1, b2, b3, b4, e'⟩ | ⟨b1, b2, b3, e'⟩ <;>
    rw [e, e'] at h <;> omega

section Sel

variable {q w k t : ℕ}

/-- **On the wires of the selection the numbering of the amplified word is `nuB`.** -/
theorem θf_fSel {b J nl : ℕ} (hb : 1 ≤ b) (hk : b + J = k + 1)
    (u : (Fin 2 ⊕ (Fin (k + 1) ⊕ (Fin q ⊕ Fin w))) ⊕ Fin t) :
    θf q w k b J t nl
        ((Rk.rk (Amp.fSel u : Amp.GW (Fin q) w k t) : Fin (Rk.card (Amp.GW (Fin q) w k t))) :
          ℕ) =
      nuB nl (q + w) J (k + 1) u := by
  have eb : k + 1 - J = b := by omega
  rcases u with (j | l | d | x) | s
  · -- a mode bit
    have hj : (j : ℕ) < 2 := j.isLt
    simp only [Amp.fSel, Sum.elim_inl, Block.hSel, Block.mW, Rk.rk_inl, Rk.rk_inr, Rk.card_sum,
      Rk.card_fin, Rk.rk_fin, θf, nuB, modeN, Coins.Pers]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    by_cases hJ : J = 0
    · rw [if_pos (by omega), if_pos hJ]
      all_goals omega
    · rw [if_neg (by omega), if_neg hJ]
      all_goals omega
  · -- a label bit
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨i, rfl⟩
    · simp only [Amp.fSel, Sum.elim_inl, Block.hSel, Block.labW_zero, Block.pW, Rk.rk_inl,
        Rk.rk_inr, Rk.card_sum, Rk.card_fin, Rk.rk_fin, θf, nuB, Coins.Pers, Fin.val_zero]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    · have hi : (i : ℕ) < k := i.isLt
      simp only [Amp.fSel, Sum.elim_inl, Block.hSel, Block.labW_succ, Block.pW, Rk.rk_inl,
        Rk.rk_inr, Rk.card_sum, Rk.card_fin, Rk.rk_fin, θf, nuB, idxN, Fin.val_succ, eb]
      rw [if_neg (by omega), if_pos (by omega)]
      by_cases hl : (i : ℕ) + 1 < b
      · rw [if_pos (by omega), if_pos hl]
        all_goals omega
      · rw [if_neg (by omega), if_neg hl]
        all_goals omega
  · -- a data wire
    have hd : (d : ℕ) < q := d.isLt
    simp only [Amp.fSel, Sum.elim_inl, Block.hSel, Block.dW, Rk.rk_inl, Rk.rk_fin, θf, nuB, eb]
    rw [if_pos (by omega)]
  · -- a work wire
    have hx : (x : ℕ) < w := x.isLt
    simp only [Amp.fSel, Sum.elim_inl, Block.hSel, Block.wW, Rk.rk_inl, Rk.rk_inr, Rk.card_fin,
      Rk.rk_fin, θf, nuB, eb]
    rw [if_pos (by omega)]
  · -- a temporary of the selection
    have hs : (s : ℕ) < t := s.isLt
    simp only [Amp.fSel, Sum.elim_inr, Rk.rk_inl, Rk.rk_inr, Rk.card_sum, Rk.card_fin, Rk.rk_fin,
      θf, nuB, eb, Coins.Pers]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1
    omega

end Sel

/-! ### The counted numbering -/

/-- The counted number of a temporary of the batch tree (`tmpN`). -/
def tmpNR (nl nR J b s : ℕ) : Cnt ℕ := do
  let j₂ ← addN J J
  let c₁ ← ltC s j₂
  if c₁ then do
    let s₂ ← addN s 2
    let c₂ ← ltC s₂ j₂
    if c₂ then do
      let h ← divC s 2
      let m ← modC s 2
      let a ← subC J 2
      let d ← subC a h
      let d₃ ← mulC 3 d
      let x ← addN nl d₃
      addN x m
    else subC s₂ j₂
  else do
    let u ← subC s j₂
    let x ← addN nR u
    let y ← addN b x
    addN 2 y

lemma tmpNR_val (nl nR J b s : ℕ) : (tmpNR nl nR J b s).val = tmpN nl nR J b s := by
  have e : J + J = 2 * J := by omega
  by_cases h1 : s < 2 * J
  · by_cases h2 : s + 2 < 2 * J
    · simp only [tmpNR, tmpN, val_bind, addN_val, ltC_val, e, h1, h2, decide_true, if_true,
        divC_val, modC_val, subC_val, mulC_val]
    · simp only [tmpNR, tmpN, val_bind, addN_val, ltC_val, e, h1, h2, decide_true,
        decide_false, Bool.false_eq_true, if_true, if_false, subC_val]
  · simp only [tmpNR, tmpN, val_bind, addN_val, ltC_val, e, h1, decide_false,
      Bool.false_eq_true, if_false, subC_val]
    all_goals omega

/-- The counted number of an index bit (`idxN`). -/
def idxNR (b nl i : ℕ) : Cnt ℕ := do
  let i₁ ← addN i 1
  let c ← ltC i₁ b
  if c then addN 3 i
  else do
    let m ← subC i₁ b
    let m₃ ← mulC 3 m
    let x ← addN nl m₃
    addN x 2

lemma idxNR_val (b nl i : ℕ) : (idxNR b nl i).val = idxN b nl i := by
  by_cases h : i + 1 < b
  · simp only [idxNR, idxN, val_bind, addN_val, ltC_val, h, decide_true, if_true]
  · simp only [idxNR, idxN, val_bind, addN_val, ltC_val, subC_val, mulC_val, h, decide_false,
      Bool.false_eq_true, if_false]

/-- The counted number of a mode bit (`modeN`). -/
def modeNR (J hi m : ℕ) : Cnt ℕ := do
  let c ← ltC J 1
  if c then pure m
  else do
    let lo ← subC hi 3
    addN lo m

lemma modeNR_val (J hi m : ℕ) : (modeNR J hi m).val = modeN J hi m := by
  by_cases h : J < 1
  · simp only [modeNR, modeN, val_bind, ltC_val, h, decide_true, if_true, val_pure]
  · simp only [modeNR, modeN, val_bind, ltC_val, subC_val, addN_val, h, decide_false,
      Bool.false_eq_true, if_false]

/-- The counted numbering from the flag on (`r ≥ a_k + 4`, `a_k = q + w + k`). -/
def θR7 (b J t nl a ak hi r : ℕ) : Cnt ℕ := do
  let a₅ ← addN ak 5
  let c₆ ← ltC r a₅
  if c₆ then addN hi r
  else do
    let e₅ ← addN a₅ t
    let c₇ ← ltC r e₅
    if c₇ then do
      let s ← subC r a₅
      tmpNR nl a J b s
    else addN hi r

/-- The counted numbering from the second coin on (`r ≥ a_k + 1`). -/
def θR5 (b J t nl a ak r : ℕ) : Cnt ℕ := do
  let j₃ ← mulC 3 J
  let hi ← addN nl j₃
  let a₂ ← addN ak 2
  let c₄ ← ltC r a₂
  if c₄ then addN hi r
  else do
    let a₄ ← addN ak 4
    let c₅ ← ltC r a₄
    if c₅ then do
      let m ← subC r a₂
      modeNR J hi m
    else θR7 b J t nl a ak hi r

/-- **The counted numbering of the amplified word** on the ranks of its wires (`θf`). -/
def θR (q w k b J t nl r : ℕ) : Cnt ℕ := do
  let a ← addN q w
  let c₁ ← ltC r a
  if c₁ then do
    let x ← addN b r
    addN 2 x
  else do
    let ak ← addN a k
    let c₂ ← ltC r ak
    if c₂ then do
      let i ← subC r a
      idxNR b nl i
    else do
      let a₁ ← addN ak 1
      let c₃ ← ltC r a₁
      if c₃ then pure 2
      else θR5 b J t nl a ak r

lemma θR7_val (b J t nl a ak hi r : ℕ) : (θR7 b J t nl a ak hi r).val =
    if r < ak + 5 then hi + r
    else if r < ak + 5 + t then tmpN nl a J b (r - (ak + 5)) else hi + r := by
  by_cases h1 : r < ak + 5
  · simp only [θR7, val_bind, addN_val, ltC_val, h1, decide_true, if_true]
  by_cases h2 : r < ak + 5 + t
  · simp only [θR7, val_bind, addN_val, ltC_val, subC_val, h1, h2, decide_true, decide_false,
      Bool.false_eq_true, if_true, if_false, tmpNR_val]
  · simp only [θR7, val_bind, addN_val, ltC_val, h1, h2, decide_false, Bool.false_eq_true,
      if_false]

lemma θR5_val (b J t nl a ak r : ℕ) : (θR5 b J t nl a ak r).val =
    if r < ak + 2 then nl + 3 * J + r
    else if r < ak + 4 then modeN J (nl + 3 * J) (r - (ak + 2))
    else if r < ak + 5 then nl + 3 * J + r
    else if r < ak + 5 + t then tmpN nl a J b (r - (ak + 5)) else nl + 3 * J + r := by
  by_cases h1 : r < ak + 2
  · simp only [θR5, val_bind, addN_val, mulC_val, ltC_val, h1, decide_true, if_true]
  by_cases h2 : r < ak + 4
  · simp only [θR5, val_bind, addN_val, mulC_val, ltC_val, subC_val, h1, h2, decide_true,
      decide_false, Bool.false_eq_true, if_true, if_false, modeNR_val]
  · simp only [θR5, val_bind, addN_val, mulC_val, ltC_val, h1, h2, decide_false,
      Bool.false_eq_true, if_false, θR7_val]

/-- **The counted numbering computes `θf`.** -/
theorem θR_val (q w k b J t nl r : ℕ) : (θR q w k b J t nl r).val = θf q w k b J t nl r := by
  by_cases h1 : r < q + w
  · simp only [θR, θf, val_bind, addN_val, ltC_val, h1, decide_true, if_true]
    omega
  by_cases h2 : r < q + w + k
  · simp only [θR, θf, val_bind, addN_val, ltC_val, subC_val, h1, h2, decide_true,
      decide_false, Bool.false_eq_true, if_true, if_false, idxNR_val]
  by_cases h3 : r < q + w + k + 1
  · simp only [θR, θf, val_bind, addN_val, ltC_val, h1, h2, h3, decide_true,
      decide_false, Bool.false_eq_true, if_true, if_false, val_pure]
  · simp only [θR, θf, val_bind, addN_val, ltC_val, h1, h2, h3, decide_false,
      Bool.false_eq_true, if_false, θR5_val]

/-- The cost of the counted number of a temporary, for operands below `2^Z`. -/
lemma tmpNR_cost_le {Z nl nR J b s : ℕ} (hZ : nl + nR + 3 * J + b + s + 4 < 2 ^ Z) :
    (tmpNR nl nR J b s).cost ≤ 11 * cB Z := by
  have lt : ∀ x, x ≤ nl + nR + 3 * J + b + s + 4 → x < 2 ^ Z := fun x hx => by omega
  have c1 := cN_le_cB (lt J (by omega)) (lt J (by omega))
  have c2 := cN_le_cB (lt s (by omega)) (lt (J + J) (by omega))
  have c3 := cN_le_cB (lt s (by omega)) (lt 2 (by omega))
  have c4 := cN_le_cB (lt (s + 2) (by omega)) (lt (J + J) (by omega))
  have c5 := cN_le_cB (lt J (by omega)) (lt 2 (by omega))
  have c6 := cN_le_cB (lt (J - 2) (by omega)) (lt (s / 2) (by omega))
  have c7 := cN_le_cB (lt 3 (by omega)) (lt (J - 2 - s / 2) (by omega))
  have c8 := cN_le_cB (lt nl (by omega)) (lt (3 * (J - 2 - s / 2)) (by omega))
  have c9 := cN_le_cB (lt (nl + 3 * (J - 2 - s / 2)) (by omega)) (lt (s % 2) (by omega))
  have c10 := cN_le_cB (lt s (by omega)) (lt (J + J) (by omega))
  have c11 := cN_le_cB (lt nR (by omega)) (lt (s - (J + J)) (by omega))
  have c12 := cN_le_cB (lt b (by omega)) (lt (nR + (s - (J + J))) (by omega))
  have c13 := cN_le_cB (lt 2 (by omega)) (lt (b + (nR + (s - (J + J)))) (by omega))
  by_cases h1 : s < J + J
  · by_cases h2 : s + 2 < J + J
    · simp only [tmpNR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, h2,
        decide_true, if_true, divC_cost, divC_val, modC_cost, modC_val, subC_cost, subC_val,
        mulC_cost, mulC_val]
      omega
    · simp only [tmpNR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, h2,
        decide_true, decide_false, Bool.false_eq_true, if_true, if_false, subC_cost]
      omega
  · simp only [tmpNR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1,
      decide_false, Bool.false_eq_true, if_false, subC_cost, subC_val]
    omega

/-- The cost of the counted number of an index bit, for operands below `2^Z`. -/
lemma idxNR_cost_le {Z b nl i : ℕ} (hZ : nl + 3 * i + b + 8 < 2 ^ Z) :
    (idxNR b nl i).cost ≤ 6 * cB Z := by
  have lt : ∀ x, x ≤ nl + 3 * i + b + 8 → x < 2 ^ Z := fun x hx => by omega
  have c1 := cN_le_cB (lt i (by omega)) (lt 1 (by omega))
  have c2 := cN_le_cB (lt (i + 1) (by omega)) (lt b (by omega))
  have c3 := cN_le_cB (lt 3 (by omega)) (lt i (by omega))
  have c4 := cN_le_cB (lt 3 (by omega)) (lt (i + 1 - b) (by omega))
  have c5 := cN_le_cB (lt nl (by omega)) (lt (3 * (i + 1 - b)) (by omega))
  have c6 := cN_le_cB (lt (nl + 3 * (i + 1 - b)) (by omega)) (lt 2 (by omega))
  by_cases h : i + 1 < b
  · simp only [idxNR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h,
      decide_true, if_true]
    omega
  · simp only [idxNR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
      subC_val, mulC_cost, mulC_val, h, decide_false, Bool.false_eq_true, if_false]
    omega

/-- The cost of the counted number of a mode bit, for operands below `2^Z`. -/
lemma modeNR_cost_le {Z J hi m : ℕ} (hZ : J + hi + m + 4 < 2 ^ Z) :
    (modeNR J hi m).cost ≤ 3 * cB Z := by
  have lt : ∀ x, x ≤ J + hi + m + 4 → x < 2 ^ Z := fun x hx => by omega
  have c1 := cN_le_cB (lt J (by omega)) (lt 1 (by omega))
  have c2 := cN_le_cB (lt hi (by omega)) (lt 3 (by omega))
  have c3 := cN_le_cB (lt (hi - 3) (by omega)) (lt m (by omega))
  by_cases h : J < 1
  · simp only [modeNR, cost_bind, ltC_cost, ltC_val, h, decide_true, if_true,
      cost_pure]
    omega
  · simp only [modeNR, cost_bind, ltC_cost, ltC_val, subC_cost, subC_val, addN_cost,
      h, decide_false, Bool.false_eq_true, if_false]
    omega

/-- The cost of the counted numbering from the flag on. -/
lemma θR7_cost_le {Z b J t nl a ak hi r : ℕ}
    (hZ : nl + a + 3 * J + b + ak + hi + t + r + 16 < 2 ^ Z) :
    (θR7 b J t nl a ak hi r).cost ≤ 16 * cB Z := by
  have lt : ∀ x, x ≤ nl + a + 3 * J + b + ak + hi + t + r + 16 → x < 2 ^ Z :=
    fun x hx => by omega
  have c1 := cN_le_cB (lt ak (by omega)) (lt 5 (by omega))
  have c2 := cN_le_cB (lt r (by omega)) (lt (ak + 5) (by omega))
  have c3 := cN_le_cB (lt hi (by omega)) (lt r (by omega))
  have c4 := cN_le_cB (lt (ak + 5) (by omega)) (lt t (by omega))
  have c5 := cN_le_cB (lt r (by omega)) (lt (ak + 5 + t) (by omega))
  have c6 := cN_le_cB (lt r (by omega)) (lt (ak + 5) (by omega))
  have c7 := tmpNR_cost_le (Z := Z) (nl := nl) (nR := a) (J := J) (b := b)
    (s := r - (ak + 5)) (by omega)
  by_cases h1 : r < ak + 5
  · simp only [θR7, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1,
      decide_true, if_true]
    omega
  by_cases h2 : r < ak + 5 + t
  · simp only [θR7, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
      subC_val, h1, h2, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
    omega
  · simp only [θR7, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, h2,
      decide_false, Bool.false_eq_true, if_false]
    omega

/-- The cost of the counted numbering from the second coin on. -/
lemma θR5_cost_le {Z b J t nl a ak r : ℕ}
    (hZ : 2 * nl + a + 9 * J + b + ak + t + 2 * r + 16 < 2 ^ Z) :
    (θR5 b J t nl a ak r).cost ≤ 22 * cB Z := by
  have lt : ∀ x, x ≤ 2 * nl + a + 9 * J + b + ak + t + 2 * r + 16 → x < 2 ^ Z :=
    fun x hx => by omega
  have c1 := cN_le_cB (lt 3 (by omega)) (lt J (by omega))
  have c2 := cN_le_cB (lt nl (by omega)) (lt (3 * J) (by omega))
  have c3 := cN_le_cB (lt ak (by omega)) (lt 2 (by omega))
  have c4 := cN_le_cB (lt r (by omega)) (lt (ak + 2) (by omega))
  have c5 := cN_le_cB (lt (nl + 3 * J) (by omega)) (lt r (by omega))
  have c6 := cN_le_cB (lt ak (by omega)) (lt 4 (by omega))
  have c7 := cN_le_cB (lt r (by omega)) (lt (ak + 4) (by omega))
  have c8 := cN_le_cB (lt r (by omega)) (lt (ak + 2) (by omega))
  have c9 := modeNR_cost_le (Z := Z) (J := J) (hi := nl + 3 * J) (m := r - (ak + 2)) (by omega)
  have c10 := θR7_cost_le (Z := Z) (b := b) (J := J) (t := t) (nl := nl) (a := a) (ak := ak)
    (hi := nl + 3 * J) (r := r) (by omega)
  by_cases h1 : r < ak + 2
  · simp only [θR5, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, ltC_cost,
      ltC_val, h1, decide_true, if_true]
    omega
  by_cases h2 : r < ak + 4
  · simp only [θR5, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, ltC_cost,
      ltC_val, subC_cost, subC_val, h1, h2, decide_true, decide_false, Bool.false_eq_true,
      if_true, if_false]
    omega
  · simp only [θR5, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, ltC_cost,
      ltC_val, h1, h2, decide_false, Bool.false_eq_true, if_false]
    omega

/-- **The cost of the counted numbering of the amplified word**, for operands below `2^Z`. -/
theorem θR_cost_le {Z q w k b J t nl r : ℕ}
    (hZ : 2 * nl + 9 * J + 3 * k + 3 * q + 3 * w + b + t + 2 * r + 16 < 2 ^ Z) :
    (θR q w k b J t nl r).cost ≤ 40 * cB Z := by
  have lt : ∀ x, x ≤ 2 * nl + 9 * J + 3 * k + 3 * q + 3 * w + b + t + 2 * r + 16 → x < 2 ^ Z :=
    fun x hx => by omega
  have c1 := cN_le_cB (lt q (by omega)) (lt w (by omega))
  have c2 := cN_le_cB (lt r (by omega)) (lt (q + w) (by omega))
  have c3 := cN_le_cB (lt b (by omega)) (lt r (by omega))
  have c4 := cN_le_cB (lt 2 (by omega)) (lt (b + r) (by omega))
  have c5 := cN_le_cB (lt (q + w) (by omega)) (lt k (by omega))
  have c6 := cN_le_cB (lt r (by omega)) (lt (q + w + k) (by omega))
  have c7 := cN_le_cB (lt (q + w + k) (by omega)) (lt 1 (by omega))
  have c8 := cN_le_cB (lt r (by omega)) (lt (q + w + k + 1) (by omega))
  by_cases h1 : r < q + w
  · simp only [θR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, decide_true,
      if_true]
    omega
  by_cases h2 : r < q + w + k
  · have ci := idxNR_cost_le (Z := Z) (b := b) (nl := nl) (i := r - (q + w)) (by omega)
    simp only [θR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, subC_cost,
      subC_val, h1, h2, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
    omega
  by_cases h3 : r < q + w + k + 1
  · simp only [θR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, h2, h3,
      decide_true, decide_false, Bool.false_eq_true, if_true, if_false, cost_pure]
    omega
  · have c9 := θR5_cost_le (Z := Z) (b := b) (J := J) (t := t) (nl := nl) (a := q + w)
      (ak := q + w + k) (r := r) (by omega)
    simp only [θR, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val, h1, h2, h3,
      decide_false, Bool.false_eq_true, if_false]
    omega

end BatchD

end Gen

end Graded
