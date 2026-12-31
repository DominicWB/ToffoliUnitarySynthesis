import GradedSynthesis.Gen.LeafLookup
import GradedSynthesis.Gen.LeafCircCost

/-!
# The cost of generating the leaf lookups and the selected call (Section 7.1)

Explicit bounds on the bit operations charged by the generators of `Gen/LeafLookup.lean`
(Theorem 2.2), with a numbering `eR` of the lookup registers costing at most `ce` on their
ranks and every operand below `2^Z` (`LkZ`):

* the classical part of a lookup: `decHiR_cost_le`, `decLoR_cost_le`, `copiesR_cost_le`,
  `prepRR_cost_le`, `hDstR_cost_le`, `preR_cost_le`, `postR_cost_le`, and the registers of the
  consumption `resListR_cost_le`, `portListR_cost_le` (all `O((2^ah + 2^al K + w) (cB Z + ce))`);
* the tables: `lkQR_cost_le` (seven operations and one bit of the lookup function);
* the selected call: `eLkR_cost_le` and the gates between the two consumptions,
  `callMidR_cost_le` (two lookups' classical parts and the leaf circuit, `leafCircR_cost_le`).
-/

open Graded.Micro.SLP

namespace Graded

namespace Gen

open Exec

namespace XorLk

open _root_.Graded.LeafCall (wd)

/-- The operand bound of a lookup: every register rank, `2^ah`, `2^al` below `2^Z`. -/
def LkZ (L ah al K Z : ℕ) : Prop :=
  L + ah + al + K + 4 * wd ah al K + 2 ^ al + 2 ^ ah + 4 < 2 ^ Z ∧ ah + 1 ≤ Z ∧ al + 1 ≤ Z

/-- The number of registers of a lookup. -/
lemma card_reg (L ah al K : ℕ) : Rk.card (_root_.Graded.XorLk.Reg L ah al K) =
    (regOff L ah al K).res + (regOff L ah al K).ww := by
  show L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (wd ah al K + wd ah al K))))))) =
    _
  simp only [regOff]
  ring

lemma two_pow_le_wd (ah al K : ℕ) : 2 ^ ah ≤ wd ah al K := le_max_left _ _
lemma two_pow_mul_le_wd (ah al K : ℕ) : 2 ^ al * K ≤ wd ah al K := le_max_right _ _

section Costs

variable {L ah al K Z : ℕ}

/-- A register family: one addition and the numbering. -/
lemma fam_cost_le (off i : ℕ) (eR : ℕ → Cnt ℕ) (ce : ℕ) (hZ : off + i < 2 ^ Z)
    (he : (eR (off + i)).cost ≤ ce) :
    (do let r ← addN off i; eR r : Cnt ℕ).cost ≤ cB Z + ce := by
  have : cN off i ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [cost_bind, addN_cost, addN_val]
  omega

variable (eR : ℕ → Cnt ℕ) (ce : ℕ) (hZ : LkZ L ah al K Z)
  (he : ∀ r, r < (regOff L ah al K).res + (regOff L ah al K).ww → (eR r).cost ≤ ce)
include hZ he

theorem decHiR_cost_le :
    (decHiR (regOff L ah al K) ah eR).cost ≤
      2 ^ (ah + 1) * ((cB Z + ce) + (cB Z + ce) + (ah + 1) * (8 * cB Z + 8)) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  have hw := two_pow_le_wd ah al K
  refine decoderR_cost_le (Z := Z) ah _ _ _ _ h2 (fun i hi => ?_) (fun r hr => ?_)
  · exact fam_cost_le _ _ eR ce (by simp only [regOff]; omega)
      (he _ (by simp only [regOff]; omega))
  · exact fam_cost_le _ _ eR ce (by simp only [regOff]; omega)
      (he _ (by simp only [regOff]; omega))

theorem decLoR_cost_le :
    (decLoR (regOff L ah al K) al eR).cost ≤
      2 ^ (al + 1) * ((cB Z + ce) + (cB Z + ce) + (al + 1) * (8 * cB Z + 8)) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  refine decoderR_cost_le (Z := Z) al _ _ _ _ h3 (fun i hi => ?_) (fun r hr => ?_)
  · exact fam_cost_le _ _ eR ce (by simp only [regOff]; omega)
      (he _ (by simp only [regOff]; omega))
  · exact fam_cost_le _ _ eR ce (by simp only [regOff]; omega)
      (he _ (by simp only [regOff]; omega))

theorem copiesR_cost_le :
    (copiesR (regOff L ah al K) al K eR).cost ≤
      2 ^ (al + 1) * (3 * cB Z + 3) + 2 ^ al * (K * (6 * cB Z + 3 * ce + 4) + 1) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  have hw := two_pow_mul_le_wd ah al K
  have hb := allBitsC_cost_le al
  have hbZ : 2 ^ (al + 1) * (3 * cB (al + 1) + 3) ≤ 2 ^ (al + 1) * (3 * cB Z + 3) :=
    Nat.mul_le_mul_left _ (by have := cB_mono h3; omega)
  have hlen := length_allBitsC al
  have hK : K < 2 ^ Z := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h]; exact Nat.two_pow_pos Z
    · have : K ≤ 2 ^ al * K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos al)
      omega
  have hf := flatMapC_cost_le (fun rb => do
    let ks ← rangeC K
    flatMapC (fun k => do
      let a ← indR (regOff L ah al K) eR rb
      let b ← dstR (regOff L ah al K) eR k
      let t ← mulC K rb
      let p ← addN k t
      let c ← pbR (regOff L ah al K) eR p
      pure [Gate.toffoli a b c]) ks) (allBitsC al).val
    (B := K * (6 * cB Z + 3 * ce + 4) + 1) (fun rb hrb => by
      have hrb' := mem_allBitsC_lt hrb
      have hKr : K * rb + K ≤ 2 ^ al * K := by
        calc K * rb + K = K * (rb + 1) := by ring
          _ ≤ K * 2 ^ al := Nat.mul_le_mul_left _ hrb'
          _ = 2 ^ al * K := Nat.mul_comm _ _
      simp only [cost_bind, rangeC_val', val_bind, flatMapC_val, List.length_flatMap, val_pure,
        List.length_cons, List.length_nil]
      have hr := rangeC_cost_le' (n := K) (Z := Z) hK
      have hi := flatMapC_cost_le (fun k => do
        let a ← indR (regOff L ah al K) eR rb
        let b ← dstR (regOff L ah al K) eR k
        let t ← mulC K rb
        let p ← addN k t
        let c ← pbR (regOff L ah al K) eR p
        pure [Gate.toffoli a b c] : ℕ → Cnt (List (Gate ℕ))) (List.range K)
        (B := 5 * cB Z + 3 * ce + 2) (fun k hk => by
          rw [List.mem_range] at hk
          have e1 := fam_cost_le (Z := Z) (regOff L ah al K).ind rb eR ce
            (by simp only [regOff]; omega) (he _ (by simp only [regOff]; omega))
          have e2 := fam_cost_le (Z := Z) (regOff L ah al K).dst k eR ce
            (by simp only [regOff]; omega) (he _ (by simp only [regOff]; omega))
          have e3 : cN K rb ≤ cB Z := cN_le_cB hK (by omega)
          have e4 : cN k (K * rb) ≤ cB Z := cN_le_cB (by omega) (by omega)
          have e5 := fam_cost_le (Z := Z) (regOff L ah al K).pb (k + K * rb) eR ce
            (by simp only [regOff]; omega) (he _ (by simp only [regOff]; omega))
          simp only [indR, dstR, pbR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val,
            cost_pure, val_bind, val_pure, List.length_cons, List.length_nil]
          simp only [cost_bind, addN_cost, addN_val] at e1 e2 e5
          omega)
      rw [List.length_range] at hi
      simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      nlinarith)
  rw [hlen] at hf
  simp only [copiesR, cost_bind]
  omega

end Costs

end XorLk

namespace XorLk

open _root_.Graded.LeafCall (wd)


lemma length_decoderR (k : ℕ) (xR eR : ℕ → Cnt ℕ) :
    (decoderR k xR eR).val.length = 2 ^ (k + 1) - 1 := by
  rw [decoderR_val id k (fun i : Fin k => (xR i).val)
    (fun a => (eR (Rk.rk a : Fin (Rk.card (Bits (Fin k))))).val) _ _ (fun i => rfl)
    (fun a => rfl), List.length_map, length_decoder]

lemma length_copiesR (o : RegOff) (al K : ℕ) (eR : ℕ → Cnt ℕ) :
    (copiesR o al K eR).val.length = 2 ^ al * K := by
  simp only [copiesR, val_bind, flatMapC_val, rangeC_val', mulC_val, addN_val, val_pure,
    List.length_flatMap, List.length_cons, List.length_nil, Nat.zero_add, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul, Nat.mul_one, length_allBitsC]

/-- The number of gates of the classical part of a lookup. -/
def prepLen (ah al K : ℕ) : ℕ := (2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K

lemma length_prepRR (o : RegOff) (ah al K : ℕ) (eR : ℕ → Cnt ℕ) :
    (prepRR o ah al K eR).val.length = prepLen ah al K := by
  simp only [prepRR, val_bind, appendC_val, List.length_append, decHiR, decLoR,
    length_decoderR, length_copiesR, prepLen]

/-- **The cost bound of the classical part of a lookup.** -/
def prepBound (ah al K Z ce : ℕ) : ℕ :=
  2 ^ (ah + 1) * ((cB Z + ce) + (cB Z + ce) + (ah + 1) * (8 * cB Z + 8)) +
    2 ^ (al + 1) * ((cB Z + ce) + (cB Z + ce) + (al + 1) * (8 * cB Z + 8)) +
    (2 ^ (al + 1) * (3 * cB Z + 3) + 2 ^ al * (K * (6 * cB Z + 3 * ce + 4) + 1)) +
    (2 * 2 ^ (ah + 1) + 2 ^ (al + 1))

section Costs2

variable {L ah al K Z : ℕ} (eR : ℕ → Cnt ℕ) (ce : ℕ) (hZ : LkZ L ah al K Z)
  (he : ∀ r, r < (regOff L ah al K).res + (regOff L ah al K).ww → (eR r).cost ≤ ce)
include hZ he

theorem prepRR_cost_le :
    (prepRR (regOff L ah al K) ah al K eR).cost ≤ prepBound ah al K Z ce := by
  have h1 := decHiR_cost_le eR ce hZ he
  have h2 := decLoR_cost_le eR ce hZ he
  have h3 := copiesR_cost_le eR ce hZ he
  have l1 := length_decoderR ah (hiR (regOff L ah al K) eR) (paR (regOff L ah al K) eR)
  have l2 := length_decoderR al (loR (regOff L ah al K) eR) (indR (regOff L ah al K) eR)
  have q1 : 1 ≤ 2 ^ (ah + 1) := Nat.one_le_two_pow
  have q2 : 1 ≤ 2 ^ (al + 1) := Nat.one_le_two_pow
  simp only [prepRR, cost_bind, appendC_cost, appendC_val, List.length_append, decHiR, decLoR,
    l1, l2] at h1 h2 ⊢
  unfold prepBound
  omega

theorem hDstR_cost_le : (hDstR (regOff L ah al K) K eR).cost ≤ K * (2 * cB Z + ce + 1) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  have hw := two_pow_mul_le_wd ah al K
  have hK : K ≤ wd ah al K := le_trans (Nat.le_mul_of_pos_left _ p1) hw
  simp only [hDstR, cost_bind, rangeC_val']
  have r1 := rangeC_cost_le' (n := K) (Z := Z) (by omega)
  have r2 := mapC_cost_le (fun k => do
    let w ← dstR (regOff L ah al K) eR k
    pure (Gate.h w) : ℕ → Cnt (Gate ℕ)) (List.range K) (B := cB Z + ce) (fun k hk => by
      rw [List.mem_range] at hk
      have := fam_cost_le (Z := Z) (regOff L ah al K).dst k eR ce
        (by simp only [regOff]; omega) (he _ (by simp only [regOff]; omega))
      simp only [dstR, cost_bind, cost_pure] at this ⊢
      omega)
  rw [List.length_range] at r2
  nlinarith

theorem preR_cost_le : (preR (regOff L ah al K) ah al K eR).cost ≤
    K * (2 * cB Z + ce + 1) + prepBound ah al K Z ce + (K + 1) := by
  have h1 := hDstR_cost_le eR ce hZ he
  have h2 := prepRR_cost_le eR ce hZ he
  simp only [preR, cost_bind, appendC_cost, hDstR, val_bind, rangeC_val', mapC_val,
    List.length_map, List.length_range] at h1 ⊢
  omega

theorem postR_cost_le : (postR (regOff L ah al K) ah al K eR).cost ≤
    prepBound ah al K Z ce + (prepLen ah al K + 1) + K * (2 * cB Z + ce + 1) +
      (prepLen ah al K + 1) := by
  have h1 := hDstR_cost_le eR ce hZ he
  have h2 := prepRR_cost_le eR ce hZ he
  have l := length_prepRR (regOff L ah al K) ah al K eR
  simp only [postR, cost_bind, appendC_cost, Leaf.reverseC_cost, Leaf.reverseC_val,
    List.length_reverse, l]
  omega

theorem resListR_cost_le : (resListR (regOff L ah al K) eR).cost ≤
    (regOff L ah al K).ww * (2 * cB Z + ce + 1) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  simp only [resListR, cost_bind, rangeC_val']
  have r1 := rangeC_cost_le' (n := (regOff L ah al K).ww) (Z := Z)
    (by simp only [regOff]; omega)
  have r2 := mapC_cost_le (resR (regOff L ah al K) eR) (List.range (regOff L ah al K).ww)
    (B := cB Z + ce) (fun k hk => by
      rw [List.mem_range] at hk
      exact fam_cost_le (Z := Z) _ k eR ce (by simp only [regOff] at hk ⊢; omega)
        (he _ (by simp only [regOff] at hk ⊢; omega)))
  rw [List.length_range] at r2
  nlinarith

theorem portListR_cost_le : (portListR (regOff L ah al K) eR).cost ≤
    (regOff L ah al K).ww * (2 * cB Z + ce + 1) := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  simp only [portListR, cost_bind, rangeC_val']
  have r1 := rangeC_cost_le' (n := (regOff L ah al K).ww) (Z := Z)
    (by simp only [regOff]; omega)
  have r2 := mapC_cost_le (paR (regOff L ah al K) eR) (List.range (regOff L ah al K).ww)
    (B := cB Z + ce) (fun k hk => by
      rw [List.mem_range] at hk
      exact fam_cost_le (Z := Z) _ k eR ce (by simp only [regOff] at hk ⊢; omega)
        (he _ (by simp only [regOff] at hk ⊢; omega)))
  rw [List.length_range] at r2
  nlinarith

end Costs2

lemma regOffR_cost_le {Z : ℕ} (L ah al K : ℕ) (hZ : LkZ L ah al K Z) :
    (regOffR L ah al K).cost ≤ (ah + 2 * al + 10) * cB Z := by
  obtain ⟨h1, h2, h3⟩ := hZ
  have p1 := Nat.two_pow_pos al
  have p2 := Nat.two_pow_pos ah
  have hw := LeafCall.wdR_cost_le (Z := Z) ah al K
    (by have := two_pow_mul_le_wd ah al K; have := two_pow_le_wd ah al K; omega) h2 h3
  have hp := pow2C_cost_le al
  have hp' : al * cB (al + 1) ≤ al * cB Z := Nat.mul_le_mul_left _ (cB_mono h3)
  have e1 : cN L ah ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN (L + ah) al ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN (L + ah + al) K ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN (L + ah + al + K) (wd ah al K) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN (L + ah + al + K + wd ah al K) (wd ah al K) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have e6 : cN (L + ah + al + K + wd ah al K + wd ah al K) (2 ^ al) ≤ cB Z :=
    cN_le_cB (by omega) (by omega)
  have e7 : cN (wd ah al K) (wd ah al K) ≤ cB Z := cN_le_cB (by omega) (by omega)
  simp only [regOffR, cost_bind, addN_cost, addN_val, LeafCall.wdR_val, pow2C_val, cost_pure]
  nlinarith

/-- **The cost of an entry of the matrix of the phase state**: seven operations and one bit of
the lookup function (costing at most `ct`). -/
theorem lkQR_cost_le {Z : ℕ} (w P2h P2lK K : ℕ) (fR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (x i j ct : ℕ)
    (hZ : i + j + w + P2h + P2lK + K < 2 ^ Z) (ht : ∀ a b c d, (fR a b c d).cost ≤ ct) :
    (lkQR w P2h P2lK K fR x i j).cost ≤ 7 * cB Z + ct := by
  have e1 : cN i w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN j w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN j w ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 := LeafCall.tableMatFR_cost_le (Z := Z) P2h P2lK K (tabZR fR x) i (j - w) ct
    (by omega) (fun a b c => ht x a b c)
  unfold lkQR lkFR
  by_cases h1 : i < w
  · by_cases h2 : j < w
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_true h2, ↓reduceIte,
        cost_pure]
      omega
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, decide_eq_false h2,
        ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val]
      omega
  · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, ↓reduceIte, Bool.false_eq_true,
      cost_pure]
    omega

end XorLk

namespace SelLeaf

open _root_.Graded.LeafCall (wd)

/-- The placement of the lookup registers costs at most `6 cB Z`. -/
theorem eLkR_cost_le {Z : ℕ} (b : Bool) (o : XorLk.RegOff) (K S0 r : ℕ)
    (hZ : S0 + r + o.dst + o.pa + o.res + o.ww + K + 2 < 2 ^ Z) :
    (eLkR b o K S0 r).cost ≤ 6 * cB Z := by
  have e1 : cN r o.dst ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e2 : cN S0 r ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e3 : cN r o.pa ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e4 : cN r o.dst ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e5 : cN 2 (r - o.dst) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e6 : cN r K ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e7 : cN S0 (r - K) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e8 : cN r o.res ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e9 : cN (S0 + (r - K)) o.ww ≤ cB Z := cN_le_cB (by omega) (by omega)
  unfold eLkR
  by_cases h1 : r < o.dst
  · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_true h1, ↓reduceIte, addN_cost]
    omega
  · by_cases h2 : r < o.pa
    · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, decide_eq_true h2,
        ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost]
      omega
    · cases b
      · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, decide_eq_false h2,
          ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost, addN_val, cost_pure]
        omega
      · by_cases h3 : r < o.res
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, decide_eq_false h2,
            decide_eq_true h3, ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost,
            addN_val, cost_pure]
          omega
        · simp only [cost_bind, ltC_cost, ltC_val, decide_eq_false h1, decide_eq_false h2,
            decide_eq_false h3, ↓reduceIte, Bool.false_eq_true, subC_cost, subC_val, addN_cost,
            addN_val]
          omega

end SelLeaf


/-! ### The selected call -/

namespace SelLeaf

open _root_.Graded.LeafCall (wd)

lemma length_legalListR_le (gs : List (Gate ℕ)) :
    (Leaf.legalListR gs).val.length ≤ 3 * gs.length := by
  simp only [Leaf.legalListR, flatMapC_val, List.length_flatMap]
  calc (gs.map fun g => (Leaf.legalR g).val.length).sum ≤ (gs.map fun _ => 3).sum :=
        List.sum_le_sum fun g _ => Leaf.length_legalR_le g
    _ = 3 * gs.length := by simp [Nat.mul_comm]

section CallCost

variable {bexp m K L ah al : ℕ} {C : Type} [Rk C]

/-- The number of wires of the call. -/
local notation "NS" => Rk.card (_root_.Graded.SelLeaf.SW bexp m K L ah al C)
/-- The number of the interpreter's wires and the workspace. -/
local notation "S0" =>
  Rk.card ((_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ⊕ C)

/-- The placement of the lookup registers stays among the call's wires. -/
lemma eLkR_lt (b : Bool) (r : ℕ) (hr : r < Rk.card (_root_.Graded.XorLk.Reg L ah al K)) :
    (eLkR b (XorLk.regOff L ah al K) K S0 r).val < NS := by
  have h := eLkR_val (bexp := bexp) (m := m) (C := C) b (Rk.unrk ⟨r, hr⟩)
  rw [Rk.rk_unrk] at h
  rw [show r = ((⟨r, hr⟩ : Fin _) : ℕ) from rfl, h]
  exact (Rk.rk _).isLt

lemma card_reg_le : Rk.card (_root_.Graded.XorLk.Reg L ah al K) ≤ NS + K := by
  rw [XorLk.card_reg]
  show _ ≤ S0 + (L + (ah + (al + (wd ah al K + (wd ah al K + (2 ^ al +
    (wd ah al K + wd ah al K + (wd ah al K + wd ah al K)))))))) + K
  simp only [XorLk.regOff]
  omega

lemma card_PLT_le : Rk.card (_root_.Graded.Micro.PL bexp m K ⊕
    Fin (_root_.Graded.Micro.tL bexp m K)) ≤ NS := by
  show _ ≤ S0 + _
  show Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) ≤
    Rk.card (_root_.Graded.Micro.PL bexp m K ⊕ Fin (_root_.Graded.Micro.tL bexp m K)) +
      Rk.card C + _
  omega

/-- **The cost of the gates between the two consumptions of the call** (the first lookup's
`post`, the interpreter, the second lookup's `pre`): with the call's numbering `sR` costing at
most `cs` on its ranks with numbers below `2^Z`, `6 |SW| + 6 K + 2 < 2^Z`, `LkZ` and `LeafZ`. -/
theorem callMidR_cost_le {Z : ℕ} (B : ℕ) (sR : ℕ → Cnt ℕ) (cs : ℕ)
    (hZ : 6 * NS + 6 * K + 2 < 2 ^ Z) (hL : XorLk.LkZ L ah al K Z)
    (hLf : Micro.LeafZ B bexp m K Z)
    (hs : ∀ r, r < NS → (sR r).cost ≤ cs) (hsv : ∀ r, r < NS → (sR r).val < 2 ^ Z) :
    (callMidR B bexp m K L ah al S0 sR).cost ≤
      (ah + 2 * al + 10) * cB Z +
      (XorLk.prepBound ah al K Z (6 * cB Z + cs) + (XorLk.prepLen ah al K + 1) +
        K * (2 * cB Z + (6 * cB Z + cs) + 1) + (XorLk.prepLen ah al K + 1)) +
      (Micro.decBound B bexp m K Z (3 * cB Z + cs) +
        1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1) * (cs + cB Z + 1) +
        (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) * (3 * cB Z + 4)) +
      (K * (2 * cB Z + (6 * cB Z + cs) + 1) + XorLk.prepBound ah al K Z (6 * cB Z + cs) +
        (K + 1)) +
      (XorLk.prepLen ah al K + K + 1) +
      (XorLk.prepLen ah al K + K + 3 * (20 * _root_.Graded.Micro.nD bexp m K + 2 * m +
        200 * bexp + 200) + 1) := by
  have hp2 := Nat.two_pow_pos al
  have hcr := card_reg_le (bexp := bexp) (m := m) (K := K) (L := L) (ah := ah) (al := al) (C := C)
  have hcR := XorLk.card_reg L ah al K
  have hcP := card_PLT_le (bexp := bexp) (m := m) (K := K) (L := L) (ah := ah) (al := al) (C := C)
  have hcP' := Micro.card_PLT bexp m K
  -- the numberings of the two lookups
  have he : ∀ b : Bool, ∀ r, r < (XorLk.regOff L ah al K).res + (XorLk.regOff L ah al K).ww →
      (Micro.thenR (eLkR b (XorLk.regOff L ah al K) K S0) sR r).cost ≤ 6 * cB Z + cs := by
    intro b r hr
    rw [Micro.thenR_cost]
    have hdst : (XorLk.regOff L ah al K).dst ≤ (XorLk.regOff L ah al K).res := by
      simp only [XorLk.regOff]; omega
    have hpa : (XorLk.regOff L ah al K).pa ≤ (XorLk.regOff L ah al K).res := by
      simp only [XorLk.regOff]; omega
    have hS0 : S0 ≤ NS := by
      show S0 ≤ S0 + _
      omega
    have h1 := eLkR_cost_le (Z := Z) b (XorLk.regOff L ah al K) K S0 r (by omega)
    have h2 := hs _ (eLkR_lt (bexp := bexp) (m := m) (C := C) b r (by omega))
    omega
  have h1 := XorLk.regOffR_cost_le L ah al K hL
  have h2 := XorLk.postR_cost_le _ _ hL (he false)
  have h4 := XorLk.preR_cost_le _ _ hL (he true)
  have h3 := Micro.leafCircR_cost_le B bexp m K sR cs hLf (fun r hr => hs r (by omega))
    (fun r hr => hsv r (by omega))
  have lp := XorLk.length_prepRR (XorLk.regOff L ah al K) ah al K
    (Micro.thenR (eLkR false (XorLk.regOff L ah al K) K S0) sR)
  have lpost : (XorLk.postR (XorLk.regOff L ah al K) ah al K
      (Micro.thenR (eLkR false (XorLk.regOff L ah al K) K S0) sR)).val.length =
        XorLk.prepLen ah al K + K := by
    simp only [XorLk.postR, val_bind, appendC_val, Leaf.reverseC_val, List.length_append,
      List.length_reverse, lp, XorLk.hDstR, rangeC_val', mapC_val, List.length_map,
      List.length_range]
  have lcI : (cIR B bexp m K sR).val.length ≤ 3 * (20 * _root_.Graded.Micro.nD bexp m K +
      2 * m + 200 * bexp + 200) := by
    have lc := length_legalListR_le (Micro.leafGR B bexp m K sR).val
    have lg := Micro.length_leafGR_le B bexp m K sR
    show (Leaf.legalListR (Micro.leafGR B bexp m K sR).val).val.length ≤ _
    omega
  have h3' : (cIR B bexp m K sR).cost ≤ Micro.decBound B bexp m K Z (3 * cB Z + cs) +
      1000 * (_root_.Graded.Micro.nD bexp m K + m + bexp + 1) * (cs + cB Z + 1) +
      (20 * _root_.Graded.Micro.nD bexp m K + 2 * m + 200 * bexp + 200) * (3 * cB Z + 4) := h3
  simp only [callMidR, cost_bind, XorLk.regOffR_val, appendC_cost, appendC_val,
    List.length_append, lpost]
  omega


/-- The numbering of the registers of lookup `b` costs at most `6 cB Z + cs`. -/
lemma heLk_cost {Z : ℕ} (b : Bool) (sR : ℕ → Cnt ℕ) (cs : ℕ) (hZ : 6 * NS + 6 * K + 2 < 2 ^ Z)
    (hs : ∀ r, r < NS → (sR r).cost ≤ cs) :
    ∀ r, r < (XorLk.regOff L ah al K).res + (XorLk.regOff L ah al K).ww →
      (Micro.thenR (eLkR b (XorLk.regOff L ah al K) K S0) sR r).cost ≤ 6 * cB Z + cs := by
  intro r hr
  have hp2 := Nat.two_pow_pos al
  have hcr := card_reg_le (bexp := bexp) (m := m) (K := K) (L := L) (ah := ah) (al := al) (C := C)
  have hcR := XorLk.card_reg L ah al K
  rw [Micro.thenR_cost]
  have hdst : (XorLk.regOff L ah al K).dst ≤ (XorLk.regOff L ah al K).res := by
    simp only [XorLk.regOff]; omega
  have hpa : (XorLk.regOff L ah al K).pa ≤ (XorLk.regOff L ah al K).res := by
    simp only [XorLk.regOff]; omega
  have hS0 : S0 ≤ NS := by
    show S0 ≤ S0 + _
    omega
  have h1 := eLkR_cost_le (Z := Z) b (XorLk.regOff L ah al K) K S0 r (by omega)
  have h2 := hs _ (eLkR_lt (bexp := bexp) (m := m) (C := C) b r (by omega))
  omega

theorem callPreR_cost_le {Z : ℕ} (sR : ℕ → Cnt ℕ) (cs : ℕ) (hZ : 6 * NS + 6 * K + 2 < 2 ^ Z)
    (hL : XorLk.LkZ L ah al K Z) (hs : ∀ r, r < NS → (sR r).cost ≤ cs) :
    (callPreR L ah al K S0 sR).cost ≤ (ah + 2 * al + 10) * cB Z +
      (K * (2 * cB Z + (6 * cB Z + cs) + 1) + XorLk.prepBound ah al K Z (6 * cB Z + cs) +
        (K + 1)) := by
  have h1 := XorLk.regOffR_cost_le L ah al K hL
  have h2 := XorLk.preR_cost_le _ _ hL (heLk_cost (bexp := bexp) (m := m) (C := C) false sR cs
    hZ hs)
  simp only [callPreR, cost_bind, XorLk.regOffR_val]
  omega

theorem callPostR_cost_le {Z : ℕ} (sR : ℕ → Cnt ℕ) (cs : ℕ) (hZ : 6 * NS + 6 * K + 2 < 2 ^ Z)
    (hL : XorLk.LkZ L ah al K Z) (hs : ∀ r, r < NS → (sR r).cost ≤ cs) :
    (callPostR L ah al K S0 sR).cost ≤ (ah + 2 * al + 10) * cB Z +
      (XorLk.prepBound ah al K Z (6 * cB Z + cs) + (XorLk.prepLen ah al K + 1) +
        K * (2 * cB Z + (6 * cB Z + cs) + 1) + (XorLk.prepLen ah al K + 1)) := by
  have h1 := XorLk.regOffR_cost_le L ah al K hL
  have h2 := XorLk.postR_cost_le _ _ hL (heLk_cost (bexp := bexp) (m := m) (C := C) true sR cs
    hZ hs)
  simp only [callPostR, cost_bind, XorLk.regOffR_val]
  omega

theorem callRegsR_cost_le {Z : ℕ} (b : Bool) (sR : ℕ → Cnt ℕ) (cs : ℕ)
    (hZ : 6 * NS + 6 * K + 2 < 2 ^ Z) (hL : XorLk.LkZ L ah al K Z)
    (hs : ∀ r, r < NS → (sR r).cost ≤ cs) :
    (callRegsR b L ah al K S0 sR).cost ≤ (ah + 2 * al + 10) * cB Z +
      2 * ((XorLk.regOff L ah al K).ww * (2 * cB Z + (6 * cB Z + cs) + 1)) := by
  have h1 := XorLk.regOffR_cost_le L ah al K hL
  have h2 := XorLk.resListR_cost_le _ _ hL (heLk_cost (bexp := bexp) (m := m) (C := C) b sR cs
    hZ hs)
  have h3 := XorLk.portListR_cost_le _ _ hL (heLk_cost (bexp := bexp) (m := m) (C := C) b sR cs
    hZ hs)
  simp only [callRegsR, cost_bind, XorLk.regOffR_val, cost_pure]
  omega

end CallCost

end SelLeaf

end Gen

end Graded
