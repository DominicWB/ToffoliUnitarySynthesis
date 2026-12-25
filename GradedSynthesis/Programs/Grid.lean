import GradedSynthesis.Semantics.Decoder
import Mathlib.Tactic.DeriveFintype

/-!
# Grid selection of a binary coefficient module (Lemma 11.2)

For a label `x = (r, c)` with `L₁` row bits and `L₂` column bits and matrices
`F r c ∈ 𝔽₂^{w×w}`, the gadget implements the selected module

`|r, c, a, b⟩ ↦ (-1)^{aᵀ F(r,c) b} |r, c, a, b⟩`

with clean temporaries. Construction: one-hot row and column flags, Toffoli copies
`A_i = [i = r] a`, `B_j = [j = c] b` into `2^{L₁} + 2^{L₂}` bank words, the fixed CZ layer whose
`(i, j)` block is `F i j`, and the reverse computation. Non-Clifford cost
`2(2^{L₁} + 2^{L₂} − 2 + (2^{L₁} + 2^{L₂}) w)`.

The gadget is proved on its own wire type `GridW` and transported to a circuit's wires along an
injective map (`Circ.listOp_map`).
-/

open Matrix

namespace Graded

/-- Wires of the grid gadget. -/
inductive GridW (L₁ L₂ w : ℕ)
  | lr : Fin L₁ → GridW L₁ L₂ w
  | lc : Fin L₂ → GridW L₁ L₂ w
  | pa : Fin w → GridW L₁ L₂ w
  | pb : Fin w → GridW L₁ L₂ w
  | er : Bits (Fin L₁) → GridW L₁ L₂ w
  | ec : Bits (Fin L₂) → GridW L₁ L₂ w
  | ba : Bits (Fin L₁) → Fin w → GridW L₁ L₂ w
  | bb : Bits (Fin L₂) → Fin w → GridW L₁ L₂ w
  deriving DecidableEq, Fintype

namespace GridW

variable {L₁ L₂ w : ℕ}

/-- Temporary wires of the gadget. -/
def IsTemp : GridW L₁ L₂ w → Prop
  | er _ => True
  | ec _ => True
  | ba _ _ => True
  | bb _ _ => True
  | _ => False

/-- A string whose temporaries are all zero. -/
def Clean (z : Bits (GridW L₁ L₂ w)) : Prop :=
  (∀ i, z (er i) = false) ∧ (∀ j, z (ec j) = false) ∧ (∀ i k, z (ba i k) = false) ∧
    ∀ j l, z (bb j l) = false

end GridW

namespace Circ

open GridW

variable {L₁ L₂ w : ℕ}

/-- The Toffoli triples of the two copy layers. -/
def gridCopies (L₁ L₂ w : ℕ) : List (GridW L₁ L₂ w × GridW L₁ L₂ w × GridW L₁ L₂ w) :=
  ((allBits L₁).flatMap fun i => (List.finRange w).map fun k => (er i, pa k, ba i k)) ++
    ((allBits L₂).flatMap fun j => (List.finRange w).map fun l => (ec j, pb l, bb j l))

/-- The forward (classical) half of the grid. -/
def gridFwd (L₁ L₂ w : ℕ) : List (Gate (GridW L₁ L₂ w)) :=
  decoder L₁ lr er ++ decoder L₂ lc ec ++ (gridCopies L₁ L₂ w).map tofOf

/-- The fixed CZ layer with blocks `F i j`. -/
def gridMid (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    List (Gate (GridW L₁ L₂ w)) :=
  (allBits L₁).flatMap fun i => (allBits L₂).flatMap fun j => czReg (F i j) (ba i) (bb j)

/-- The grid gadget. -/
def grid (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    List (Gate (GridW L₁ L₂ w)) :=
  gridFwd L₁ L₂ w ++ gridMid F ++ (gridFwd L₁ L₂ w).reverse

lemma gridFwd_classical : ∀ g ∈ gridFwd L₁ L₂ w, Classical g := by
  intro g hg
  simp only [gridFwd, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact decoder_classical _ _ _ g hg
  · exact decoder_classical _ _ _ g hg
  · exact xorLayer_classical _ g hg

lemma gridMid_diag (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Diag (gridMid F) := by
  intro g hg
  simp only [gridMid, List.mem_flatMap] at hg
  obtain ⟨i, -, j, -, hg⟩ := hg
  exact czReg_diag _ _ _ g hg

/-- Value of an XOR layer at a target hit by exactly one triple. -/
lemma xorVal_cons_eq {ι : Type*} [DecidableEq ι] (g : ι × ι × ι) (gs : List (ι × ι × ι))
    (z : Bits ι) (v : ι) :
    xorVal (g :: gs) z v = if g.2.2 = v then xor (z g.1 && z g.2.1) (xorVal gs z v)
      else xorVal gs z v := rfl

lemma xorVal_of_not_target {ι : Type*} [DecidableEq ι] (gs : List (ι × ι × ι)) (z : Bits ι)
    (v : ι) (hv : ∀ g ∈ gs, g.2.2 ≠ v) : xorVal gs z v = false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [xorVal_cons_eq, if_neg (hv g List.mem_cons_self)]
    exact ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))

lemma xorVal_of_unique {ι : Type*} [DecidableEq ι] (gs : List (ι × ι × ι)) (z : Bits ι)
    (g : ι × ι × ι) (hg : g ∈ gs) (huniq : ∀ g' ∈ gs, g'.2.2 = g.2.2 → g' = g)
    (hnd : gs.Nodup) : xorVal gs z g.2.2 = (z g.1 && z g.2.1) := by
  induction gs with
  | nil => simp at hg
  | cons g₀ gs ih =>
    rw [xorVal_cons_eq]
    rcases List.mem_cons.1 hg with rfl | hg'
    · rw [if_pos rfl, xorVal_of_not_target gs z _ (fun g' hg' h => (List.nodup_cons.1 hnd).1
        (huniq g' (List.mem_cons_of_mem _ hg') h ▸ hg'))]
      simp
    · have hne : g₀.2.2 ≠ g.2.2 := fun h => (List.nodup_cons.1 hnd).1
        (huniq g₀ List.mem_cons_self h ▸ hg')
      rw [if_neg hne]
      exact ih hg' (fun g' hg'' => huniq g' (List.mem_cons_of_mem _ hg''))
        (List.nodup_cons.1 hnd).2

lemma sum_allBits {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Bits (Fin k) → M) :
    ((allBits k).map f).sum = ∑ a, f a := by
  rw [← List.sum_toFinset f (nodup_allBits k)]
  congr 1
  ext a; simp [mem_allBits]

lemma listPh_czReg {ι : Type*} [Fintype ι] [DecidableEq ι] {m m' : ℕ}
    (F : Matrix (Fin m) (Fin m') (ZMod 2)) (a : Fin m → ι) (b : Fin m' → ι) (z : Bits ι) :
    listPh (czReg F a b) z = sgn (zbil F (z ∘ a) (z ∘ b)) := by
  have h := listOp_czReg F a b
  rw [listOp_eq_mono _ (fun g hg => (czReg_diag F a b g hg).1), listFn_diag (czReg_diag F a b)]
    at h
  have := congrFun (congrFun h z) z
  simpa using this

/-- Monomial diagonal matrices agreeing on the support of `E`. -/
lemma mono_id_mul_congr {α K : Type*} [Fintype α] [DecidableEq α] {θ θ' : α → ℂ}
    (E : Matrix α K ℂ) (h : ∀ z k, E z k ≠ 0 → θ z = θ' z) :
    mono id θ * E = mono id θ' * E := by
  ext z k
  simp only [mono_id_eq_diagonal, Matrix.diagonal_mul]
  by_cases hE : E z k = 0
  · simp [hE]
  · rw [h z k hE]

/-- Values computed by the forward half of the grid on a clean string. -/
lemma gridFwd_apply (z : Bits (GridW L₁ L₂ w)) (hz : GridW.Clean z) :
    (∀ i k, listFn (gridFwd L₁ L₂ w) z (ba i k) = (decide (z ∘ lr = i) && z (pa k))) ∧
      ∀ j l, listFn (gridFwd L₁ L₂ w) z (bb j l) = (decide (z ∘ lc = j) && z (pb l)) := by
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
  obtain ⟨d1a, d1b⟩ := listFn_decoder L₁ lr er (fun a b h => by injection h)
    (fun i a h => by cases h) z hz1
  set z₁ := listFn (decoder L₁ lr er) z with hz₁
  obtain ⟨d2a, d2b⟩ := listFn_decoder L₂ lc ec (fun a b h => by injection h)
    (fun i a h => by cases h) z₁ (fun j => by rw [d1b _ (fun a h => by cases h)]; exact hz2 j)
  set z₂ := listFn (decoder L₂ lc ec) z₁ with hz₂
  have hctrl : ∀ g ∈ gridCopies L₁ L₂ w, ∀ g' ∈ gridCopies L₁ L₂ w,
      g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
    intro g hg g' hg'
    simp only [gridCopies, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hg hg'
    rcases hg with ⟨i, -, k, rfl⟩ | ⟨j, -, l, rfl⟩ <;>
      rcases hg' with ⟨i', -, k', rfl⟩ | ⟨j', -, l', rfl⟩ <;>
      exact ⟨by simp, by simp⟩
  have hnd : (gridCopies L₁ L₂ w).Nodup := by
    unfold gridCopies
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_finRange w).map (fun k k' h => by simpa using h), ?_⟩
      exact (nodup_allBits L₁).pairwise_of_forall_ne (fun i _ i' _ hii' => by
        rw [Function.onFun, List.disjoint_left]
        intro t ht ht'
        simp only [List.mem_map, List.mem_finRange, true_and] at ht ht'
        obtain ⟨k, rfl⟩ := ht
        obtain ⟨k', h⟩ := ht'
        simp only [Prod.mk.injEq, er.injEq] at h
        exact hii' h.1.symm)
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => (List.nodup_finRange w).map (fun l l' h => by simpa using h), ?_⟩
      exact (nodup_allBits L₂).pairwise_of_forall_ne (fun j _ j' _ hjj' => by
        rw [Function.onFun, List.disjoint_left]
        intro t ht ht'
        simp only [List.mem_map, List.mem_finRange, true_and] at ht ht'
        obtain ⟨l, rfl⟩ := ht
        obtain ⟨l', h⟩ := ht'
        simp only [Prod.mk.injEq, ec.injEq] at h
        exact hjj' h.1.symm)
    · intro t ht t' ht' h
      subst h
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht ht'
      obtain ⟨i, -, k, rfl⟩ := ht
      obtain ⟨j, -, l, h⟩ := ht'
      simp at h
  have hz₂ba : ∀ i k, z₂ (ba i k) = false := fun i k => by
    rw [d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h)]; exact hz3 i k
  have hz₂bb : ∀ j l, z₂ (bb j l) = false := fun j l => by
    rw [d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h)]; exact hz4 j l
  have hz₂er : ∀ i, z₂ (er i) = decide (z ∘ lr = i) := fun i => by
    rw [d2b _ (fun a h => by cases h), d1a]
  have hz₂ec : ∀ j, z₂ (ec j) = decide (z ∘ lc = j) := fun j => by
    rw [d2a]
    congr 2
    funext t
    simp only [Function.comp_apply]
    rw [d1b _ (fun a h => by cases h)]
  have hz₂pa : ∀ k, z₂ (pa k) = z (pa k) := fun k => by
    rw [d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h)]
  have hz₂pb : ∀ l, z₂ (pb l) = z (pb l) := fun l => by
    rw [d2b _ (fun a h => by cases h), d1b _ (fun a h => by cases h)]
  have hfwd : listFn (gridFwd L₁ L₂ w) z = listFn ((gridCopies L₁ L₂ w).map tofOf) z₂ := by
    simp only [gridFwd, listFn_append, Function.comp_apply]
    rfl
  constructor
  · intro i k
    rw [hfwd, listFn_xorLayer _ hctrl, hz₂ba]
    have hmem : (er i, pa k, ba i k) ∈ gridCopies L₁ L₂ w := by
      simp only [gridCopies, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inl ⟨i, mem_allBits _ _, k, rfl⟩
    have := xorVal_of_unique _ z₂ (er i, pa k, ba i k) hmem (by
      intro g' hg' h
      simp only [gridCopies, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hg'
      rcases hg' with ⟨i', -, k', rfl⟩ | ⟨j', -, l', rfl⟩
      · simp only [ba.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      · simp at h) hnd
    simp only at this
    rw [this, hz₂er, hz₂pa]
    simp
  · intro j l
    rw [hfwd, listFn_xorLayer _ hctrl, hz₂bb]
    have hmem : (ec j, pb l, bb j l) ∈ gridCopies L₁ L₂ w := by
      simp only [gridCopies, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and]
      exact Or.inr ⟨j, mem_allBits _ _, l, rfl⟩
    have := xorVal_of_unique _ z₂ (ec j, pb l, bb j l) hmem (by
      intro g' hg' h
      simp only [gridCopies, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hg'
      rcases hg' with ⟨i', -, k', rfl⟩ | ⟨j', -, l', rfl⟩
      · simp at h
      · simp only [bb.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl) hnd
    simp only at this
    rw [this, hz₂ec, hz₂pb]
    simp

lemma zbil_masked {m : ℕ} (F : Matrix (Fin m) (Fin m) (ZMod 2)) (p q : Bool) (x y : Bits (Fin m)) :
    zbil F (fun k => p && x k) (fun l => q && y l) = if p ∧ q then zbil F x y else 0 := by
  unfold zbil
  cases p <;> cases q <;> simp

/-- **Grid phase.** On a clean string the grid applies `(-1)^{aᵀ F(r,c) b}`. -/
theorem grid_phase (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2))
    (z : Bits (GridW L₁ L₂ w)) (hz : GridW.Clean z) :
    listPh (gridMid F) (listFn (gridFwd L₁ L₂ w) z) =
      sgn (zbil (F (z ∘ lr) (z ∘ lc)) (z ∘ pa) (z ∘ pb)) := by
  obtain ⟨hA, hB⟩ := gridFwd_apply z hz
  set y := listFn (gridFwd L₁ L₂ w) z
  rw [listPh_diag (gridMid_diag F)]
  simp only [gridMid, List.map_flatMap]
  rw [prod_flatMap']
  simp only [prod_flatMap']
  have hblk : ∀ i j, ((czReg (F i j) (ba i) (bb j)).map fun g => g.ph y).prod =
      sgn (if i = z ∘ lr ∧ j = z ∘ lc then zbil (F (z ∘ lr) (z ∘ lc)) (z ∘ pa) (z ∘ pb) else 0) := by
    intro i j
    rw [← listPh_diag (czReg_diag _ _ _), listPh_czReg]
    have e1 : y ∘ ba i = fun k => decide (z ∘ lr = i) && (z ∘ pa) k := funext fun k => hA i k
    have e2 : y ∘ bb j = fun l => decide (z ∘ lc = j) && (z ∘ pb) l := funext fun l => hB j l
    rw [e1, e2, zbil_masked]
    congr 1
    by_cases h1 : i = z ∘ lr <;> by_cases h2 : j = z ∘ lc
    · subst h1; subst h2; simp
    · simp [h2, Ne.symm h2, eq_comm]
    · simp [h1, eq_comm]
    · simp [h1, eq_comm]
  simp only [hblk]
  have hsum : ∀ i, ((allBits L₂).map fun j => sgn (if i = z ∘ lr ∧ j = z ∘ lc then
      zbil (F (z ∘ lr) (z ∘ lc)) (z ∘ pa) (z ∘ pb) else 0)).prod =
      sgn (if i = z ∘ lr then zbil (F (z ∘ lr) (z ∘ lc)) (z ∘ pa) (z ∘ pb) else 0) := by
    intro i
    rw [prod_map_sgn, sum_allBits]
    congr 1
    rw [Finset.sum_eq_single (z ∘ lc)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp only [hsum]
  rw [prod_map_sgn, sum_allBits]
  congr 1
  rw [Finset.sum_eq_single (z ∘ lr)]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- **Lemma 11.2 (grid selection).** On inputs with clean temporaries the grid implements the
selected module exactly. -/
theorem listOp_grid_mul {K : Type*}
    (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2))
    (E : Matrix (Bits (GridW L₁ L₂ w)) K ℂ) (hE : ∀ z k, E z k ≠ 0 → GridW.Clean z) :
    listOp (grid F) * E =
      mono id (fun z => sgn (zbil (F (z ∘ lr) (z ∘ lc)) (z ∘ pa) (z ∘ pb))) * E := by
  rw [grid, listOp_compute_phase_uncompute _ _ gridFwd_classical (gridMid_diag F)]
  exact mono_id_mul_congr E (fun z k hzk => grid_phase F z (hE z k hzk))

lemma cost_grid (F : Bits (Fin L₁) → Bits (Fin L₂) → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ((grid F).map Gate.cost).sum =
      2 * (2 ^ L₁ - 1 + (2 ^ L₂ - 1) + (2 ^ L₁ * w + 2 ^ L₂ * w)) := by
  have hmid : ((gridMid F).map Gate.cost).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    simp only [gridMid, List.mem_flatMap] at hg
    obtain ⟨i, -, j, -, hg⟩ := hg
    simp only [czReg, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨_, _, _, _, rfl⟩ := hg
    rfl
  have hcop : (((gridCopies L₁ L₂ w).map tofOf).map Gate.cost).sum =
      2 ^ L₁ * w + 2 ^ L₂ * w := by
    simp only [gridCopies, List.map_append, List.map_map, List.sum_append]
    simp only [sum_map_flatMap, List.map_map]
    have : ∀ (α : Type) (l : List α) (f : α → GridW L₁ L₂ w × GridW L₁ L₂ w × GridW L₁ L₂ w),
        ((l.map ((Gate.cost ∘ tofOf) ∘ f))).sum = l.length := by
      intro α l f
      induction l with
      | nil => rfl
      | cons a l ih => simp [tofOf, Gate.cost, ih]; ring
    simp only [this, List.length_finRange, List.map_const', List.sum_replicate, length_allBits,
      smul_eq_mul]
  have hfwd : ((gridFwd L₁ L₂ w).map Gate.cost).sum =
      2 ^ L₁ - 1 + (2 ^ L₂ - 1) + (2 ^ L₁ * w + 2 ^ L₂ * w) := by
    simp only [gridFwd, List.map_append, List.sum_append, cost_decoder, hcop]
  simp only [grid, List.map_append, List.sum_append, hmid, hfwd, List.map_reverse,
    List.sum_reverse]
  ring

end Circ

end Graded
