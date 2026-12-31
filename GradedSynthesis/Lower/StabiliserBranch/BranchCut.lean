import GradedSynthesis.Lower.StabiliserBranch.ToffoliCount
import GradedSynthesis.Lower.Width

/-!
# Dividing a branch with Toffoli gates into parts

The paper states this argument for Clifford and `T` circuits (`CliffordTLower`). Here the same argument is carried out
for circuits of Clifford and Toffoli gates, for which the paper gives the bounds in the remark after
Proposition 10.4.

As in Section 10.5 of the paper, a branch of a circuit of width at most `W` with at most `T` Toffoli
gates is divided into at most `1 + T/W` parts with at most `W` Toffoli gates each
(`exists_parts`). The qubits in use at the end of a part, in a fixed order, are the inputs of the
next part (`exists_cut`), so the maps of the parts compose. Each part has at most `W` input and
`W` output qubits, so by `branch_description` its map is given by `O(W²)` bits up to its scale, and the whole
branch by `O(W² + W T)` bits (`exists_partCodes`). Comparing with the number of output states that
are needed gives `W² + W T = Ω(N² log (1/ε))` (`width_main_term`).
-/

open Matrix

namespace Graded.Paper.Stabiliser

open Lower hiding Gate24
open GenModel DynCircGen Branch

/-! ### The width of a list of operations -/

/-- The largest number of live qubits during a list of operations. -/
def peakOps : Finset ℕ → List BranchOp → ℕ
  | L, [] => L.card
  | L, o :: ops => max L.card (peakOps (o.next L) ops)

lemma card_le_peakOps (L : Finset ℕ) (ops : List BranchOp) : L.card ≤ peakOps L ops := by
  cases ops with
  | nil => exact le_rfl
  | cons o ops => exact le_max_left _ _

lemma peakOps_after_le (L : Finset ℕ) (ops ops' : List BranchOp) :
    peakOps (after L ops) ops' ≤ peakOps L (ops ++ ops') := by
  induction ops generalizing L with
  | nil => exact le_rfl
  | cons o ops ih => exact (ih (o.next L)).trans (le_max_right _ _)

lemma peakOps_le_peakG {n : ℕ} {L : Finset ℕ} {c : DynCircGen24 n} {ops : List BranchOp}
    {out : Fin n → ℕ} (h : IsBranch L c ops out) : peakOps L ops ≤ DynCircGen24.peakG L c := by
  induction h with
  | stop L out => exact le_rfl
  | prep _ ih => exact max_le_max le_rfl ih
  | gate _ ih => exact max_le_max le_rfl ih
  | meas_false _ ih => exact max_le_max le_rfl (ih.trans (le_max_left _ _))
  | meas_true _ ih => exact max_le_max le_rfl (ih.trans (le_max_right _ _))
  | reset β _ ih => exact max_le_max le_rfl ih
  | discard β _ ih => exact max_le_max le_rfl ih

lemma peakOps_prep_le (L : Finset ℕ) (ws : List ℕ) (ops : List BranchOp) :
    peakOps L (ws.map .prep ++ ops) ≤ peakOps (after L (ws.map .prep)) ops := by
  induction ws generalizing L with
  | nil => exact le_rfl
  | cons w ws ih =>
    refine max_le ?_ (ih (insert w L))
    refine le_trans (Finset.card_le_card ?_) (card_le_peakOps _ _)
    intro v hv
    exact mem_after_prep.2 (Or.inl hv)

/-! ### Cutting a portion of a branch -/

/-- The order of the live qubits at a cut. -/
noncomputable def cutOrder (M : Finset ℕ) : Fin M.card ≃ Wr M := M.equivFin.symm

/-- The value of all the live qubits in order. -/
lemma outG_cutOrder (M : Finset ℕ) (u : Bits (Wr (restG M fun i => (cutOrder M i).1)))
    (x : Bits (Fin M.card)) (z : Bits (Wr M)) :
    outG M (fun i => (cutOrder M i).1) u x z = if z = x ∘ (cutOrder M).symm then 1 else 0 := by
  refine if_congr ⟨fun h => funext fun w => ?_, ?_⟩ rfl rfl
  · have h1 := h.1 ((cutOrder M).symm w) (cutOrder M _).2
    have h2 : (⟨(cutOrder M ((cutOrder M).symm w)).1, (cutOrder M _).2⟩ : Wr M) = w := by
      rw [Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [h2] at h1
    exact h1
  · rintro rfl
    refine ⟨fun i hi => ?_, fun r => ?_⟩
    · change x ((cutOrder M).symm ⟨(cutOrder M i).1, hi⟩) = x i
      rw [Subtype.coe_eta, Equiv.symm_apply_apply]
    · have hr := Finset.mem_filter.1 r.2
      exact absurd (congrArg Subtype.val ((cutOrder M).apply_symm_apply ⟨r.1, hr.1⟩)) (hr.2 _)

/-- **Cutting a portion of a branch** (Section 10.5). If the operations are `ops₁` followed by
`ops₂`, the map is the product of the maps of two portions. The outputs of the first portion are
all the qubits in use at the cut, in some order, and the inputs of the second portion are the same
qubits in the same order. -/
theorem exists_cut {a b : ℕ} (P : Portion a b) (ops₁ ops₂ : List BranchOp)
    (h : P.ops = ops₁ ++ ops₂) :
    ∃ (P₁ : Portion a (after P.live ops₁).card) (P₂ : Portion (after P.live ops₁).card b),
      P₁.ops = ops₁ ∧ P₂.ops = ops₂ ∧ P₂.live = after P.live ops₁ ∧
      (∀ i, P₁.out i = (P₂.inp i).1) ∧ P.map = P₂.map * P₁.map := by
  obtain ⟨L, inp, ops, out, rest, hv, hinj, hout⟩ := P
  change ops = ops₁ ++ ops₂ at h
  subst h
  have hA := after_append L ops₁ ops₂
  obtain ⟨hv₁, hv₂⟩ := validOps_append.1 hv
  let P₁ : Portion a (after L ops₁).card :=
    { live := L, inp := inp, ops := ops₁, out := fun i => (cutOrder (after L ops₁) i).1,
      rest := fun _ => false, valid := hv₁,
      out_injective := fun i i' h' => (cutOrder _).injective (Subtype.ext h'),
      out_live := fun i => (cutOrder _ i).2 }
  let P₂ : Portion (after L ops₁).card b :=
    { live := after L ops₁, inp := cutOrder _, ops := ops₂, out := out,
      rest := fun r => rest ⟨r.1, mem_restG_congr hA.symm r.2⟩, valid := hv₂,
      out_injective := hinj, out_live := fun i => by rw [← hA]; exact hout i }
  refine ⟨P₁, P₂, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  have h1 : ∀ x y, P₁.map x y = mapOn L ops₁ (x ∘ (cutOrder _).symm) (y ∘ inp.symm) := by
    intro x y
    change (outG (after L ops₁) (fun i => (cutOrder (after L ops₁) i).1) _ * mapOn L ops₁) x _ = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ (cutOrder _).symm)]
    · rw [outG_cutOrder, if_pos rfl, one_mul]
    · intro z _ hz
      rw [outG_cutOrder, if_neg hz, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  ext x y
  change (outG (after L (ops₁ ++ ops₂)) out rest * mapOn L (ops₁ ++ ops₂)) x (y ∘ inp.symm) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h2 : ∑ z, P₂.map x z * P₁.map z y =
      ∑ z : Bits (Wr (after L ops₁)), (outG (after (after L ops₁) ops₂) out P₂.rest *
        mapOn (after L ops₁) ops₂) x z * mapOn L ops₁ z (y ∘ inp.symm) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (cutOrder _) (Equiv.refl Bool)) _ _ fun z => ?_
    rw [h1]
    rfl
  rw [h2]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← sum_bits_congr hA]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mapOn_append, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc, ← outG_congr hA P₂.rest x z]

/-! ### Maps of parts as operators on `W` qubits -/

lemma extB_injective {k W : ℕ} (hk : k ≤ W) :
    Function.Injective (extB : Bits (Fin k) → Bits (Fin W)) := by
  intro x x' h
  funext l
  have h1 := congrFun h ⟨l.1, l.2.trans_le hk⟩
  simpa [extB, l.2] using h1

/-- A matrix between `a` and `b` qubits as an operator on `W` qubits: the other qubits are
zero. -/
noncomputable def padM (W : ℕ) {a b : ℕ} (M : Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ) :
    Op (Fin W) :=
  bemb extB * M * (bemb (extB : Bits (Fin a) → Bits (Fin W)))ᴴ

lemma padM_mul (W : ℕ) {a b m : ℕ} (hm : m ≤ W) (A : Matrix (Bits (Fin b)) (Bits (Fin m)) ℂ)
    (B : Matrix (Bits (Fin m)) (Bits (Fin a)) ℂ) : padM W (A * B) = padM W A * padM W B := by
  have h1 : (bemb (extB : Bits (Fin m) → Bits (Fin W)))ᴴ *
      bemb (extB : Bits (Fin m) → Bits (Fin W)) = (1 : Op (Fin m)) :=
    conjTranspose_bemb_mul_bemb (extB_injective hm)
  unfold padM
  calc bemb (extB : Bits (Fin b) → Bits (Fin W)) * (A * B) *
        (bemb (extB : Bits (Fin a) → Bits (Fin W)))ᴴ
      = bemb (extB : Bits (Fin b) → Bits (Fin W)) * A * (1 : Op (Fin m)) * B *
        (bemb (extB : Bits (Fin a) → Bits (Fin W)))ᴴ := by
        rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h1]; simp only [Matrix.mul_assoc]

lemma padM_smul (W : ℕ) {a b : ℕ} (c : ℂ) (M : Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ) :
    padM W (c • M) = c • padM W M := by
  rw [padM, Matrix.mul_smul, Matrix.smul_mul, padM]

lemma padM_apply {W a b : ℕ} (ha : a ≤ W) (hb : b ≤ W)
    (M : Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ) (x : Bits (Fin b)) (y : Bits (Fin a)) :
    padM W M (extB x) (extB y) = M x y := by
  have h1 : padM W M (extB x) (extB y) =
      ((bemb (extB : Bits (Fin b) → Bits (Fin W)))ᴴ * padM W M *
        bemb (extB : Bits (Fin a) → Bits (Fin W)) :
          Matrix (Bits (Fin b)) (Bits (Fin a)) ℂ) x y := by
    rw [mul_bemb_apply, Matrix.mul_apply, Finset.sum_eq_single (extB x)]
    · rw [conjTranspose_apply, bemb_apply, if_pos rfl, star_one, one_mul]
    · intro z _ hz
      rw [conjTranspose_apply, bemb_apply, if_neg hz, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (bemb (extB : Bits (Fin b) → Bits (Fin W)))ᴴ * padM W M *
      bemb (extB : Bits (Fin a) → Bits (Fin W)) = M := by
    unfold padM
    calc _ = ((bemb (extB : Bits (Fin b) → Bits (Fin W)))ᴴ *
            bemb (extB : Bits (Fin b) → Bits (Fin W)) : Op (Fin b)) * M *
          ((bemb (extB : Bits (Fin a) → Bits (Fin W)))ᴴ *
            bemb (extB : Bits (Fin a) → Bits (Fin W)) : Op (Fin a)) := by
          simp only [Matrix.mul_assoc]
      _ = M := by
          rw [conjTranspose_bemb_mul_bemb (extB_injective hb),
            conjTranspose_bemb_mul_bemb (extB_injective ha), Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2]

/-- The operator of a part with at most `W` inputs, `W` outputs and `W` Toffoli gates. -/
def IsPart (W : ℕ) (M : Op (Fin W)) : Prop :=
  ∃ (a b : ℕ) (P : Portion a b), a ≤ W ∧ b ≤ W ∧ P.tofCount ≤ W ∧ M = padM W P.map

/-- The parts of a portion whose operations are cut into the given lists. -/
lemma parts_of_lists {W : ℕ} (qs : List (List BranchOp)) (hqs : qs ≠ [])
    (htof : ∀ q ∈ qs, tofs q ≤ W) : ∀ {a b : ℕ} (P : Portion a b), P.ops = qs.flatten →
    a ≤ W → b ≤ W → peakOps P.live P.ops ≤ W →
    ∃ Ms : List (Op (Fin W)), Ms.length = qs.length ∧ (∀ M ∈ Ms, IsPart W M) ∧
      padM W P.map = Ms.prod := by
  induction qs with
  | nil => exact absurd rfl hqs
  | cons q qs ih =>
    intro a b P hP ha hb hpk
    by_cases hq : qs = []
    · subst hq
      refine ⟨[padM W P.map], rfl, fun M hM => ?_, by simp⟩
      rw [List.mem_singleton] at hM
      refine ⟨a, b, P, ha, hb, ?_, hM⟩
      have h1 : P.ops = q := by simpa using hP
      rw [Portion.tofCount, h1]
      exact htof q List.mem_cons_self
    · rw [List.flatten_cons] at hP
      obtain ⟨P₁, P₂, h1, h2, h3, -, hmap⟩ := exists_cut P q qs.flatten hP
      have hm : peakOps (after P.live q) qs.flatten ≤ W := by
        rw [hP] at hpk
        exact (peakOps_after_le _ _ _).trans hpk
      have hc : (after P.live q).card ≤ W := (card_le_peakOps _ _).trans hm
      obtain ⟨Ms, hlen, hMs, hprod⟩ := ih hq (fun q' hq' => htof q' (List.mem_cons_of_mem _ hq'))
        P₂ h2 hc hb (by rw [h2, h3]; exact hm)
      refine ⟨Ms ++ [padM W P₁.map], by simp [hlen], fun M hM => ?_, ?_⟩
      · rcases List.mem_append.1 hM with hM | hM
        · exact hMs M hM
        · rw [List.mem_singleton] at hM
          refine ⟨a, _, P₁, ha, hc, ?_, hM⟩
          rw [Portion.tofCount, h1]
          exact htof q List.mem_cons_self
      · rw [hmap, padM_mul W hc, hprod, List.prod_append, List.prod_singleton]

/-- **The parts of a branch** (Section 10.5): a portion of a branch of width at most `W ≥ 1` with
`t` Toffoli gates is a product of at most `1 + t/W` parts, each with at most `W` inputs, `W`
outputs and `W` Toffoli gates. -/
theorem exists_parts {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (P : Portion a b) (ha : a ≤ W) (hb : b ≤ W)
    (hpk : peakOps P.live P.ops ≤ W) :
    ∃ Ms : List (Op (Fin W)), Ms.length ≤ P.tofCount / W + 1 ∧ (∀ M ∈ Ms, IsPart W M) ∧
      padM W P.map = Ms.prod := by
  have hf : ∀ o : BranchOp, o.tof ≤ 1 := by
    intro o
    cases o with
    | gate g =>
      cases g with
      | base g => exact Gate.tof_le_one g
      | cliff1 _ _ _ => exact Nat.zero_le 1
    | prep _ => exact Nat.zero_le 1
    | meas _ _ => exact Nat.zero_le 1
    | reset _ _ => exact Nat.zero_le 1
    | discard _ _ => exact Nat.zero_le 1
  obtain ⟨qs, hflat, hseg, hlen⟩ := exists_segments BranchOp.tof hf W hW P.ops
  by_cases hq : qs = []
  · have h0 : P.ops = [] := by rw [← hflat, hq]; rfl
    obtain ⟨Ms, h1, h2, h3⟩ := parts_of_lists (W := W) [[]] (by simp)
      (fun q hq' => by rw [List.mem_singleton.1 hq']; exact Nat.zero_le W) P (by rw [h0]; rfl)
      ha hb hpk
    exact ⟨Ms, by rw [h1]; simp, h2, h3⟩
  · obtain ⟨Ms, h1, h2, h3⟩ := parts_of_lists qs hq hseg P hflat.symm ha hb hpk
    exact ⟨Ms, by rw [h1]; exact hlen, h2, h3⟩

/-! ### The description of a branch by its parts -/

/-- The description of a part: the numbers of inputs, outputs and Toffoli gates, and the bits of
the stabiliser generators on at most `5W` qubits. -/
abbrev PartCode (W : ℕ) :=
  Fin (W + 1) × Fin (W + 1) × Fin (W + 1) × Bits (Fin (5 * W * (10 * W + 1)))

lemma card_partCode {W : ℕ} (hW : 1 ≤ W) : Fintype.card (PartCode W) ≤ 2 ^ (58 * W ^ 2) := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  have h1 : W + 1 ≤ 2 ^ W := Nat.lt_two_pow_self
  calc (W + 1) * ((W + 1) * ((W + 1) * 2 ^ (5 * W * (10 * W + 1))))
      ≤ 2 ^ W * (2 ^ W * (2 ^ W * 2 ^ (5 * W * (10 * W + 1)))) := by gcongr
    _ = 2 ^ (W + (W + (W + 5 * W * (10 * W + 1)))) := by rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (58 * W ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **One decoder for all parts**: up to a nonzero scalar, the operator of every nonzero part is
the value of the decoder at some description. -/
theorem exists_partDecoder (W : ℕ) : ∃ dec : PartCode W → Op (Fin W),
    ∀ M, IsPart W M → M ≠ 0 → ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • M := by
  choose dec hdec using branch_description
  refine ⟨fun s => padM W (dec s.1 s.2.1 s.2.2.1 (extB s.2.2.2)), ?_⟩
  rintro M ⟨a, b, P, ha, hb, ht, rfl⟩ hM
  have hP0 : P.map ≠ 0 := by
    intro h0
    apply hM
    rw [h0, padM, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨s, c, hc, hs⟩ := hdec a b P.tofCount P rfl hP0
  have hlen : (a + b + 3 * P.tofCount) * (2 * (a + b + 3 * P.tofCount) + 1) ≤
      5 * W * (10 * W + 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨P.tofCount, by omega⟩, extB s), c, hc, ?_⟩
  have hext : (extB (extB s : Bits (Fin (5 * W * (10 * W + 1)))) :
      Bits (Fin ((a + b + 3 * P.tofCount) * (2 * (a + b + 3 * P.tofCount) + 1)))) = s := by
    funext i
    simp only [extB, i.2.trans_le hlen, i.2, dif_pos]
  change padM W (dec a b P.tofCount (extB (extB s))) = _
  rw [hext, hs, padM_smul]

/-- The descriptions of the parts of a product of nonzero parts. -/
lemma exists_partCodes {W : ℕ} {dec : PartCode W → Op (Fin W)}
    (hdec : ∀ M, IsPart W M → M ≠ 0 → ∃ s, ∃ c : ℂ, c ≠ 0 ∧ dec s = c • M)
    (Ms : List (Op (Fin W))) (hMs : ∀ M ∈ Ms, IsPart W M) (h0 : Ms.prod ≠ 0) :
    ∃ cs : List (PartCode W), cs.length = Ms.length ∧ ∃ c : ℂ, c ≠ 0 ∧
      (cs.map dec).prod = c • Ms.prod := by
  induction Ms with
  | nil => exact ⟨[], rfl, 1, one_ne_zero, by simp⟩
  | cons M Ms ih =>
    rw [List.prod_cons] at h0
    obtain ⟨cs, hlen, c, hc, hcs⟩ := ih (fun M' hM' => hMs M' (List.mem_cons_of_mem _ hM'))
      (right_ne_zero_of_mul h0)
    obtain ⟨s, d, hd, hs⟩ := hdec M (hMs M List.mem_cons_self) (left_ne_zero_of_mul h0)
    refine ⟨s :: cs, by simp [hlen], d * c, mul_ne_zero hd hc, ?_⟩
    rw [List.map_cons, List.prod_cons, List.prod_cons, hs, hcs, smul_mul_smul_comm]

/-- The number of descriptions of a branch by its parts: `O(W² + W T)` bits. -/
lemma card_parts_le {W : ℕ} (hW : 1 ≤ W) (T : ℕ) :
    Fintype.card (BList (PartCode W) (T / W + 1)) ≤ 2 ^ (59 * (W ^ 2 + W * T) + 1) := by
  have h1 : 1 ≤ Fintype.card (PartCode W) := Fintype.card_pos
  set G := T / W + 1 with hG
  have hGW : W ^ 2 * G ≤ W ^ 2 + W * T := by
    have h2 : W * (T / W) ≤ T := Nat.mul_div_le T W
    calc W ^ 2 * G = W ^ 2 + W * (W * (T / W)) := by rw [hG]; ring
      _ ≤ W ^ 2 + W * T := by gcongr
  have hG1 : G ≤ W ^ 2 * G := Nat.le_mul_of_pos_left _ (by positivity)
  calc Fintype.card (BList (PartCode W) G) ≤ (G + 1) * Fintype.card (PartCode W) ^ G :=
        BList.card_le h1
    _ ≤ 2 ^ G * (2 ^ (58 * W ^ 2)) ^ G := by
        gcongr
        · exact Nat.lt_two_pow_self
        · exact card_partCode hW
    _ = 2 ^ (G + 58 * (W ^ 2 * G)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (59 * (W ^ 2 + W * T) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The width and the Toffoli count** (Section 10.5): if circuits of width at most `W` with at
most `T` Toffoli gates approximate every unitary of dimension `N` to diamond error `ε` and
`N² log₂ (1/ε) ≥ 2^21`, then `W² + W T ≥ N² log₂ (1/ε) / 2^25`. -/
theorem width_main_term {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hL : (2 : ℝ) ^ 21 ≤ (N : ℝ) ^ 2 * ell ε)
    (F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N)
    (hF : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε)
    (W T : ℕ) (hW : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).peakWidth ≤ W)
    (hT : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).tofCount ≤ T) :
    (N : ℝ) ^ 2 * ell ε / 2 ^ 25 ≤ (W : ℝ) ^ 2 + W * T := by
  have hk1 : 1 ≤ Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  -- the width bounds the number of data qubits
  have hnW : ∀ U ∈ unitaryGroup (Fin N) ℂ, (F U).n ≤ W := fun U hU => by
    have h1 := GenModel.peak_ge_n (F U).toGen
    rw [(F U).toGen_peakWidth] at h1
    exact h1.trans (hW U hU)
  have hkn : ∀ U, Nat.clog 2 N ≤ (F U).n := fun U => Nat.clog_le_of_le_pow (F U).dim_le
  have hkW : Nat.clog 2 N ≤ W := (hkn 1).trans (hnW 1 (one_mem _))
  have hW1 : 1 ≤ W := hk1.trans hkW
  obtain ⟨dec, hdec⟩ := exists_partDecoder W
  let val : BList (PartCode W) (T / W + 1) → Matrix (Fin N) (Fin N) ℂ := fun d =>
    Matrix.of fun i j => (d.toList.map dec).prod (binEnc W i) (binEnc W j)
  have hvol := volume_of_desc hN hε0 hε1 hL val fun U hU => by
    obtain ⟨hw, he, ha⟩ := hF U hU
    obtain ⟨K, hK, hK0, hgood⟩ := exists_good_branch_bell (by omega) (F U) hw hU
      (by linarith) ha
    obtain ⟨P, hP, ⟨ops, out, hv, hinj, hout, u, hb, hPw⟩, hPK⟩ :=
      exists_portion_of_kraus (F U) hw (cliffordToffoli_of_elem he) hK
    have hPL : P.live = Finset.range (Nat.clog 2 N) := by rw [hPw]; rfl
    have hPo : P.ops = (extraQubits (Nat.clog 2 N) (F U).n).map .prep ++ ops := by rw [hPw]; rfl
    have hc := portion_compress hPK
    have hP0 : P.map ≠ 0 := by
      intro h0
      refine hK0 (hc.symm.trans (Matrix.ext fun i j => ?_))
      rw [of_apply, h0]; rfl
    have hpk : peakOps P.live P.ops ≤ W := by
      rw [hPL, hPo]
      refine (peakOps_prep_le _ _ _).trans ?_
      rw [after_extra (hkn U)]
      exact (peakOps_le_peakG hb).trans (hW U hU)
    obtain ⟨Ms, hlen, hMs, hprod⟩ := exists_parts hW1 P hkW hkW hpk
    have hprod0 : Ms.prod ≠ 0 := by
      rw [← hprod]
      intro h0
      refine hP0 (Matrix.ext fun x y => ?_)
      rw [← padM_apply hkW hkW P.map x y, h0]; rfl
    obtain ⟨cs, hcs, c, hc0, hval⟩ := exists_partCodes hdec Ms hMs hprod0
    obtain ⟨d, hd⟩ := BList.exists_of_length_le (G := T / W + 1) cs (by
      rw [hcs]
      exact hlen.trans (Nat.add_le_add_right (Nat.div_le_div_right (hP.trans (hT U hU))) 1))
    have hv : val d = c • compressK K := by
      rw [← hc]
      ext i j
      have hi : (i : ℕ) < 2 ^ Nat.clog 2 N := i.2.trans_le (Nat.le_pow_clog (by norm_num) N)
      have hj : (j : ℕ) < 2 ^ Nat.clog 2 N := j.2.trans_le (Nat.le_pow_clog (by norm_num) N)
      change (d.toList.map dec).prod _ _ = c • P.map _ _
      rw [hd, hval, ← hprod, Matrix.smul_apply, ← extB_binEnc hi, ← extB_binEnc hj,
        padM_apply hkW hkW]
    refine ⟨d, ?_⟩
    rw [hv]
    exact ⟨smul_ne_zero hc0 hK0, serves_smul hgood c⟩
  have hcard : (Fintype.card (BList (PartCode W) (T / W + 1)) : ℝ) ≤
      (2 : ℝ) ^ ((59 * (W ^ 2 + W * T) + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast card_parts_le hW1 T
  have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 (hvol.trans hcard)
  push_cast at h
  have hW1' : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hWT : (0 : ℝ) ≤ (W : ℝ) * T := by positivity
  nlinarith

end Graded.Paper.Stabiliser
