import GradedSynthesis.Micro.Interp

/-!
# The leaf code with remainder bits (Section 5.4, Eqs. (132)–(138))

The leaf program of integer coefficients `n_q` is stored with `B` remainder bits: one block
`[sign] [B low bits of |n_q|] 1^{⌊|n_q|/2^B⌋} [0]` per coordinate in the public order, padded with
zeros to the common length `K` (`encLB`). For `B = 7` and `2b²` coordinates the blocks take
`18b² + Σ_q ⌊|n_q|/128⌋` bits, at most `21b²` when `Σ_q |n_q| ≤ 384 b²` (`length_encListB_le`).

The decoder scan (`Micro.frun`) reads the remainder bits as intervals of widths `1, 2, …, 2^{B-1}`
and every unary bit as an interval of width `2^B`; the lookup through these pieces is the lookup
through the intervals of lengths `|n_q|` (`items_split`). Hence:

* `decLB_encLB`: on a code that fits into `K` bits the scan's lookup state is the leaf circuit's
  address decoder `Prog.asg`;
* `csemLB p`: the leaf operator decoded from **any** string `p` (`csemLB_mem_unitaryGroup`: it is
  unitary for every string);
* `csemLB_encLB`: on generated strings whose code length is at most `K` it is the exact leaf circuit `Prog.leafU`.

The declarations of the unary code (`B = 0`, `Micro.encL`, `Micro.decL`, `Micro.csemL`) are kept
unchanged.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Micro

section Code

variable (B : ℕ) (bexp m K : ℕ)

/-- **The lookup state decoded from a program string and an address**, with `B` remainder
bits. -/
def decLB (p : Bits (Fin K)) (a : Bits (Fin m)) : LSt :=
  (frun B (2 ^ Prog.k2 bexp) ⟨0, 0, false, .rem (Prog.aval a)⟩ (pbits K p)).L

variable (nq : Prog.LQb bexp → ℤ)

/-- The leaf code: one block `[sign] [B low bits] 1^{quotient} [0]` per coordinate in the public
order. -/
def encListB : List Bool :=
  blocks B (Prog.sgnL nq) (fun p => Prog.mag nq p % 2 ^ B) (fun p => Prog.mag nq p / 2 ^ B)
    (2 ^ Prog.k2 bexp)

/-- The first `K` bits of the code, with zero padding if it is shorter. -/
def encLB : Bits (Fin K) := fun i => (encListB B bexp nq).getD i false

/-- **Length of the leaf code**: `B + 2` bits per coordinate and the quotients. -/
lemma length_encListB :
    (encListB B bexp nq).length =
      (B + 2) * 2 ^ Prog.k2 bexp + ∑ q : Prog.LQb bexp, (nq q).natAbs / 2 ^ B := by
  unfold encListB
  rw [length_blocks, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold Prog.mag
  rw [Prog.sum_coordOf (fun q => (nq q).natAbs / 2 ^ B)]
  ring

/-- The pieces of the code are the intervals of the coefficients. -/
lemma items_split (N : ℕ) :
    items B (Prog.sgnL nq) (fun p => Prog.mag nq p % 2 ^ B) (fun p => Prog.mag nq p / 2 ^ B) N =
      items 0 (Prog.sgnL nq) (fun _ => 0) (Prog.mag nq) N := by
  unfold items
  apply List.map_congr_left
  intro p _
  simp only [pow_zero, mul_one, zero_add]
  rw [Nat.mod_add_div']

lemma pbits_encLB (h : (encListB B bexp nq).length ≤ K) :
    pbits K (encLB B bexp K nq) =
      encListB B bexp nq ++ List.replicate (K - (encListB B bexp nq).length) false := by
  apply List.ext_getElem
  · simp [pbits]
    omega
  · intro i h1 h2
    simp only [pbits, List.getElem_map, List.getElem_range]
    have hiK : i < K := by simpa [pbits] using h1
    rw [dif_pos hiK]
    simp only [encLB]
    rw [List.getElem_append]
    split_ifs with hl
    · rw [List.getD_eq_getElem _ _ hl]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp

/-- **The scan decodes the leaf code**: on a code that fits into `K` bits its lookup state is the
leaf circuit's address decoder. -/
theorem decLB_encLB {m : ℕ} (h : (encListB B bexp nq).length ≤ K) (a : Bits (Fin m)) :
    decLB B bexp m K (encLB B bexp K nq) a = Prog.asg nq a := by
  unfold decLB Prog.asg Prog.itemsL
  rw [pbits_encLB B bexp K nq h, frun_append, frun_zeros_L]
  obtain ⟨sg, hs⟩ := frun_blocks B (2 ^ Prog.k2 bexp) (Prog.sgnL nq)
    (fun p => Prog.mag nq p % 2 ^ B) (fun p => Prog.mag nq p / 2 ^ B)
    (fun _ => Nat.mod_lt _ (by positivity)) (.rem (Prog.aval a)) (2 ^ Prog.k2 bexp) le_rfl
  unfold encListB
  rw [hs]
  simp only
  rw [items_split]

end Code

/-! ### The leaf operator of a string -/

section Sem

variable (B bexp m K : ℕ)

/-- The selected branch operators of the decoded lookup states. -/
noncomputable def selLB (p : Bits (Fin K)) : Op (Fin m ⊕ (Unit ⊕ Fin bexp)) :=
  selectOp fun a => Prog.MsL (decLB B bexp m K p a)

/-- **The leaf operator decoded from a string** `p` (any string of `K` bits):
`H · Σ_a |a⟩⟨a| ⊗ MsL (decLB p a) · H` on `(address ⊕ flag) ⊕ data`. -/
noncomputable def csemLB (p : Bits (Fin K)) : Op (QL bexp m) :=
  liftOp Prog.eL (Logical.HcG m (Unit ⊕ Fin bexp) * selLB B bexp m K p *
    Logical.HcG m (Unit ⊕ Fin bexp))

/-- **The decoded leaf operator is unitary for every string.** -/
lemma csemLB_mem_unitaryGroup (p : Bits (Fin K)) :
    csemLB B bexp m K p ∈ Matrix.unitaryGroup (Bits (QL bexp m)) ℂ :=
  liftOp_mem_unitaryGroup Prog.eL.injective (mul_mem (mul_mem Logical.HcG_mem_unitaryGroup
    (selectOp_mem_unitaryGroup' _ fun _ => Prog.MsL_mem_unitaryGroup _))
    Logical.HcG_mem_unitaryGroup)

/-- **On generated strings whose code length is at most `K` the decoded leaf operator is the exact leaf circuit.** -/
theorem csemLB_encLB (nq : Prog.LQb bexp → ℤ) (h : (encListB B bexp nq).length ≤ K) :
    csemLB B bexp m K (encLB B bexp K nq) = Prog.leafU nq := by
  have e : (fun a => Prog.MsL (decLB B bexp m K (encLB B bexp K nq) a)) = Prog.Ms (m := m) nq := by
    funext a
    rw [decLB_encLB B bexp K nq h]
    rfl
  unfold csemLB selLB Prog.leafU Prog.leafOp
  rw [e]

end Sem

/-! ### The length of the leaf code with seven remainder bits -/

/-- **The leaf code fits into `21 b²` bits** (`b = 2^bexp`) when `Σ_q |n_q| ≤ 384 b²`: the
`2b²` coordinates take `9` bits each (sign, seven low bits, separator), and the quotients by `128`
add at most `3b²`. -/
lemma length_encListB_le (bexp : ℕ) (nq : Prog.LQb bexp → ℤ)
    (htot : Prog.tot nq ≤ 384 * (2 ^ bexp) ^ 2) :
    (encListB 7 bexp nq).length ≤ 21 * (2 ^ bexp) ^ 2 := by
  rw [length_encListB]
  have hN : 2 ^ Prog.k2 bexp = 2 * (2 ^ bexp) ^ 2 := by
    rw [Prog.k2, pow_succ, ← pow_mul]; ring
  have hq : ∑ q : Prog.LQb bexp, (nq q).natAbs / 2 ^ 7 ≤
      (∑ q : Prog.LQb bexp, (nq q).natAbs) / 128 := by
    rw [show (2 : ℕ) ^ 7 = 128 by norm_num]
    rw [Nat.le_div_iff_mul_le (by norm_num), Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => Nat.div_mul_le_self _ _
  have ht : (∑ q : Prog.LQb bexp, (nq q).natAbs) / 128 ≤ 3 * (2 ^ bexp) ^ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
    unfold Prog.tot at htot
    omega
  rw [hN]
  omega

end Micro

end Graded
