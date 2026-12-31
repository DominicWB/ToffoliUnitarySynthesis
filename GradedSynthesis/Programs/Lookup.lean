import GradedSynthesis.Programs.Grid
import GradedSynthesis.Semantics.SelTeleport

/-!
# Exact table lookup (Sections 6.1 and 7.1)

A fixed table `f : (high, low address) → K bits`. The lookup
`|x⟩|b⟩|0⟩ ↦ |x⟩|b ⊕ f(x)⟩|0⟩` is implemented by

1. one-hot indicators of the high and low address parts (prefix trees);
2. loading, for every low value `β`, the constants `f(x_high, β)` into a register `R_β` by CNOT
   parities of the high indicators (table-dependent Clifford gates);
3. XOR-ing `[x_low = β] ∧ R_β[k]` into the output bit `k` (one Toffoli per pair `(β, k)`);
4. reversing steps 2 and 1.

Non-Clifford cost `2(2^{a_h} − 1) + 2(2^{a_l} − 1) + 2^{a_l} K`, which is `O(√(MK) + K)` for a
suitable split.
-/

open Matrix

namespace Graded

/-- Wires of the lookup gadget: high and low address bits, output bits, high and low indicators,
and the `2^{a_l}` loaded registers. -/
inductive LookupW (ah al K : ℕ)
  | xh : Fin ah → LookupW ah al K
  | xl : Fin al → LookupW ah al K
  | out : Fin K → LookupW ah al K
  | eh : Bits (Fin ah) → LookupW ah al K
  | el : Bits (Fin al) → LookupW ah al K
  | reg : Bits (Fin al) → Fin K → LookupW ah al K
  deriving DecidableEq, Fintype

namespace LookupW

variable {ah al K : ℕ}

/-- Temporaries are clean. -/
def Clean (z : Bits (LookupW ah al K)) : Prop :=
  (∀ a, z (eh a) = false) ∧ (∀ b, z (el b) = false) ∧ ∀ b k, z (reg b k) = false

end LookupW

namespace Circ

open LookupW

variable {ah al K : ℕ}

/-- The pairs `(β, k)` of loaded register bits. -/
def regPairs (al K : ℕ) : List (Bits (Fin al) × Fin K) :=
  (allBits al).flatMap fun b => (List.finRange K).map fun k => (b, k)

lemma nodup_regPairs (al K : ℕ) : (regPairs al K).Nodup := by
  unfold regPairs
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => (List.nodup_finRange K).map (fun k k' h => by simpa using h), ?_⟩
  exact (nodup_allBits al).pairwise_of_forall_ne (fun b _ b' _ hbb' => by
    rw [Function.onFun, List.disjoint_left]
    intro t ht ht'
    simp only [List.mem_map, List.mem_finRange, true_and] at ht ht'
    obtain ⟨k, rfl⟩ := ht
    obtain ⟨k', h⟩ := ht'
    simp only [Prod.mk.injEq] at h
    exact hbb' h.1.symm)

lemma mem_regPairs (b : Bits (Fin al)) (k : Fin K) : (b, k) ∈ regPairs al K := by
  simp only [regPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨b, mem_allBits _ _, k, rfl⟩

/-- Parity loads of the table constants. -/
def lookupLoads (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    List (Gate (LookupW ah al K)) :=
  (regPairs al K).flatMap fun bk => parityLoad eh (fun a => f a bk.1 bk.2) (reg bk.1 bk.2)

/-- The forward (computed and later erased) part. -/
def lookupFwd (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    List (Gate (LookupW ah al K)) :=
  decoder ah xh eh ++ decoder al xl el ++ lookupLoads f

/-- Toffoli triples writing the selected register into the output. -/
def lookupCopies (ah al K : ℕ) : List (LookupW ah al K × LookupW ah al K × LookupW ah al K) :=
  (regPairs al K).map fun bk => (el bk.1, reg bk.1 bk.2, out bk.2)

/-- The lookup gadget. -/
def lookup (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) : List (Gate (LookupW ah al K)) :=
  lookupFwd f ++ (lookupCopies ah al K).map tofOf ++ (lookupFwd f).reverse

lemma lookupFwd_classical (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    ∀ g ∈ lookupFwd f, Classical g := by
  intro g hg
  simp only [lookupFwd, lookupLoads, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (hg | hg) | ⟨bk, -, hg⟩
  · exact decoder_classical _ _ _ g hg
  · exact decoder_classical _ _ _ g hg
  · exact parityLoad_classical _ _ _ g hg

/-- The loaded registers. -/
lemma listFn_lookupLoads (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits (LookupW ah al K)) (hz : ∀ a, z (eh a) = decide (z ∘ xh = a)) :
    (∀ b k, listFn (lookupLoads f) z (reg b k) = xor (z (reg b k)) (f (z ∘ xh) b k)) ∧
      ∀ v, (∀ b k, reg b k ≠ v) → listFn (lookupLoads f) z v = z v := by
  have hpar := listFn_flatMap_disjoint (regPairs al K) (nodup_regPairs al K)
    (fun bk => parityLoad eh (fun a => f a bk.1 bk.2) (reg bk.1 bk.2))
    (fun bk w => w = reg bk.1 bk.2) (fun w => ∃ a, w = eh a)
    (by
      intro bk _ g hg w hw
      simp only [parityLoad, List.mem_map] at hg
      obtain ⟨a, _, rfl⟩ := hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl rfl)
    (by
      intro bk _ g hg w hw
      simp only [parityLoad, List.mem_map] at hg
      obtain ⟨a, _, rfl⟩ := hg
      simp only [Gate.targets, List.mem_singleton] at hw
      exact hw)
    (by
      intro bk _ bk' _ hne w hw hw'
      rw [hw] at hw'
      apply hne
      simp only [reg.injEq] at hw'
      exact Prod.ext hw'.1 hw'.2)
    (by
      intro bk _ w hw hS
      obtain ⟨a, rfl⟩ := hS
      simp at hw)
    z
  refine ⟨fun b k => ?_, fun v hv => ?_⟩
  · unfold lookupLoads
    rw [hpar.1 (b, k) (mem_regPairs b k) (reg b k) rfl,
      listFn_parityLoad xh eh _ _ (fun a h => by cases h) z hz]
    simp
  · unfold lookupLoads
    exact hpar.2 v (fun bk _ h => hv bk.1 bk.2 h.symm)

lemma bv_xorVal {ι : Type*} [DecidableEq ι] (gs : List (ι × ι × ι)) (z : Bits ι) (v : ι) :
    bv (xorVal gs z v) =
      (gs.map fun g => if g.2.2 = v then bv (z g.1) * bv (z g.2.1) else 0).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [xorVal_cons_eq, List.map_cons, List.sum_cons, ← ih]
    split_ifs
    · rw [bv_xor, bv_and]
    · simp

lemma sum_regPairs {M : Type*} [AddCommMonoid M] (g : Bits (Fin al) × Fin K → M) :
    ((regPairs al K).map g).sum = ∑ b, ∑ k, g (b, k) := by
  rw [← List.sum_toFinset g (nodup_regPairs al K)]
  have : (regPairs al K).toFinset = Finset.univ := by
    ext bk
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact mem_regPairs bk.1 bk.2
  rw [this, ← Finset.univ_product_univ, Finset.sum_product]

/-- The lookup output: `out ← out ⊕ f(x)`. -/
def lookupOut (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (z : Bits (LookupW ah al K)) :
    Bits (LookupW ah al K) := fun v =>
  match v with
  | .out k => xor (z (out k)) (f (z ∘ xh) (z ∘ xl) k)
  | v => z v

lemma lookupFwd_frame (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    Frame (lookupFwd f) (fun w => ∀ k, w ≠ out k) := by
  intro g hg w hw k hwk
  subst hwk
  simp only [lookupFwd, lookupLoads, List.mem_append, List.mem_flatMap] at hg
  rcases hg with (hg | hg) | ⟨bk, -, hg⟩
  · rcases decoder_frame _ _ _ g hg _ hw with ⟨i, hi⟩ | ⟨a, ha⟩
    · cases hi
    · cases ha
  · rcases decoder_frame _ _ _ g hg _ hw with ⟨i, hi⟩ | ⟨a, ha⟩
    · cases hi
    · cases ha
  · simp only [parityLoad, List.mem_map] at hg
    obtain ⟨a, _, rfl⟩ := hg
    simp [Gate.wires] at hw

/-- Values computed by the forward part on a clean string. -/
lemma lookupFwd_apply (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits (LookupW ah al K)) (hz : LookupW.Clean z) :
    (∀ b k, listFn (lookupFwd f) z (reg b k) = f (z ∘ xh) b k) ∧
      (∀ b, listFn (lookupFwd f) z (el b) = decide (z ∘ xl = b)) := by
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨d1a, d1b⟩ := listFn_decoder ah xh eh (fun a b h => by injection h)
    (fun i a h => by cases h) z hz1
  set z₁ := listFn (decoder ah xh eh) z with hz₁
  obtain ⟨d2a, d2b⟩ := listFn_decoder al xl el (fun a b h => by injection h)
    (fun i a h => by cases h) z₁ (fun b => by rw [d1b _ (fun a h => by cases h)]; exact hz2 b)
  set z₂ := listFn (decoder al xl el) z₁ with hz₂
  have hxh : z₂ ∘ xh = z ∘ xh := by
    funext i
    simp only [Function.comp_apply]
    rw [d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h)]
  have hxl : z₁ ∘ xl = z ∘ xl := by
    funext i
    simp only [Function.comp_apply]
    rw [d1b _ (fun a h => by cases h)]
  have hgood : ∀ a, z₂ (eh a) = decide (z₂ ∘ xh = a) := by
    intro a
    rw [d2b _ (fun a h => by cases h), d1a, hxh]
  obtain ⟨l1, l2⟩ := listFn_lookupLoads f z₂ hgood
  have hfwd : listFn (lookupFwd f) z = listFn (lookupLoads f) z₂ := by
    simp only [lookupFwd, listFn_append, Function.comp_apply]
    rfl
  refine ⟨fun b k => ?_, fun b => ?_⟩
  · rw [hfwd, l1, hxh, d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h), hz3]
    simp
  · rw [hfwd, l2 _ (fun b' k h => by cases h), d2a, hxl]

/-- **The exact table lookup (Sections 6.1 and 7.1).** On clean temporaries the lookup XORs the
table value into the output register and restores every other wire. -/
theorem listFn_lookup (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits (LookupW ah al K)) (hz : LookupW.Clean z) :
    listFn (lookup f) z = lookupOut f z := by
  obtain ⟨hreg, hel⟩ := lookupFwd_apply f z hz
  set y := listFn (lookupFwd f) z with hy
  have hctrl : ∀ g ∈ lookupCopies ah al K, ∀ g' ∈ lookupCopies ah al K,
      g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
    intro g hg g' hg'
    simp only [lookupCopies, List.mem_map] at hg hg'
    obtain ⟨bk, -, rfl⟩ := hg
    obtain ⟨bk', -, rfl⟩ := hg'
    simp
  set y' := listFn ((lookupCopies ah al K).map tofOf) y with hy'
  have hy'out : ∀ k, y' (out k) = xor (z (out k)) (f (z ∘ xh) (z ∘ xl) k) := by
    intro k
    rw [hy', listFn_xorLayer _ hctrl]
    have hyout : y (out k) = z (out k) := listFn_apply_of_frame (lookupFwd_frame f) z _
      (fun h => h k rfl)
    rw [hyout]
    congr 1
    apply bv_inj
    rw [bv_xorVal]
    simp only [lookupCopies, List.map_map, Function.comp_def]
    rw [sum_regPairs]
    simp only [out.injEq]
    rw [Finset.sum_eq_single (z ∘ xl)]
    · rw [Finset.sum_eq_single k]
      · simp [hel, hreg]; rfl
      · intro k' _ hk'; simp [hk']
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro k' _
      split_ifs
      · rw [hel, decide_eq_false (fun h => hb h.symm), bv_false, zero_mul]
      · rfl
    · simp
  have hy'other : ∀ v, (∀ k, v ≠ out k) → y' v = y v := by
    intro v hv
    rw [hy', listFn_xorLayer _ hctrl, xorVal_of_not_target]
    · simp
    · intro g hg h
      simp only [lookupCopies, List.mem_map] at hg
      obtain ⟨bk, -, rfl⟩ := hg
      exact hv _ h.symm
  -- uncompute
  have hfr := lookupFwd_frame f
  have hrev : listFn (lookupFwd f).reverse y = z := listFn_reverse_apply _ z
  simp only [lookup, listFn_append, Function.comp_apply]
  rw [← hy, ← hy']
  funext v
  cases v with
  | out k =>
    rw [listFn_apply_of_frame hfr.reverse y' _ (fun h => h k rfl), hy'out]
    rfl
  | _ =>
    rw [listFn_congr_of_frame hfr.reverse y' y (fun w hw => hy'other w hw) _ (by
      intro k h; cases h), hrev]
    rfl

lemma cost_lookup (f : Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    ((lookup f).map Gate.cost).sum = 2 * (2 ^ ah - 1 + (2 ^ al - 1)) + 2 ^ al * K := by
  have hloads : ((lookupLoads f).map Gate.cost).sum = 0 := by
    unfold lookupLoads
    rw [sum_map_flatMap]
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨bk, -, rfl⟩ := hc
    exact cost_parityLoad _ _ _
  have hfwd : ((lookupFwd f).map Gate.cost).sum = 2 ^ ah - 1 + (2 ^ al - 1) := by
    simp only [lookupFwd, List.map_append, List.sum_append, cost_decoder, hloads, add_zero]
  have hcop : (((lookupCopies ah al K).map tofOf).map Gate.cost).sum = 2 ^ al * K := by
    simp only [lookupCopies, List.map_map]
    have : (Gate.cost ∘ tofOf ∘ fun bk : Bits (Fin al) × Fin K =>
        ((el bk.1 : LookupW ah al K), (reg bk.1 bk.2 : LookupW ah al K),
          (out bk.2 : LookupW ah al K))) = fun _ => 1 := by
      funext bk; rfl
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    simp [regPairs, length_allBits]
  simp only [lookup, List.map_append, List.sum_append, hfwd, hcop, List.map_reverse,
    List.sum_reverse]
  ring

end Circ

end Graded
