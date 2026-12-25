import GradedSynthesis.GNode.Ts

/-!
# Routing resources by label-controlled register swaps

In adjoint mode the time slots of a node execute the colours in reverse order, while the parent
prepares the resources of the colour list in forward order. `LCons.route` exchanges, controlled
by the adjoint label wire, the resource registers of the events `(t, r)` and `(t.rev, r)`
(controlled swaps, one Toffoli each): a consumer of the routed coefficient family
`F x (a(x) ? (t.rev, r) : (t, r))` becomes a consumer of `F`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical

/-! ### Controlled swaps -/

section CSwap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The controlled swap of `u` and `v` (Fredkin gate). -/
def cswap (c u v : ι) : List (Gate ι) := [Gate.cnot v u, Gate.toffoli c u v, Gate.cnot v u]

lemma tofFun_apply (c₁ c₂ t : ι) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) (z : Bits ι) (w : ι) :
    tofFun c₁ c₂ t z w = if w = t then xor (z t) (z c₁ && z c₂) else z w := by
  unfold tofFun
  rw [if_neg (by rintro (h | h) <;> contradiction)]
  by_cases hw : w = t
  · subst hw; rw [if_pos rfl, Function.update_self]
  · rw [if_neg hw, Function.update_of_ne hw]

lemma listFn_cswap (c u v : ι) (huv : u ≠ v) (hcu : c ≠ u) (hcv : c ≠ v) (z : Bits ι) :
    Circ.listFn (cswap c u v) z = if z c then z ∘ Equiv.swap u v else z := by
  have e : Circ.listFn (cswap c u v) z =
      cnotFun v u (tofFun c u v (cnotFun v u z)) := rfl
  rw [e]
  funext w
  simp only [cnotFun_apply v u (Ne.symm huv), tofFun_apply c u v hcv huv]
  have hvu : v ≠ u := Ne.symm huv
  by_cases hwu : w = u
  · subst hwu
    simp only [if_true, if_neg huv, if_neg hcu, if_neg hcv, if_neg hvu]
    by_cases hzc : z c
    · simp only [hzc, if_true, Function.comp_apply, Equiv.swap_apply_left, Bool.true_and]
      cases z w <;> cases z v <;> rfl
    · simp only [Bool.not_eq_true] at hzc
      simp only [hzc, Bool.false_and, Bool.xor_false, Bool.false_eq_true, if_false]
      cases z w <;> cases z v <;> rfl
  · by_cases hwv : w = v
    · subst hwv
      simp only [if_true, if_neg hwu, if_neg hcv, if_neg hcu, if_neg hvu]
      by_cases hzc : z c
      · simp only [hzc, if_true, Function.comp_apply, Equiv.swap_apply_right, Bool.true_and]
        cases z w <;> cases z u <;> rfl
      · simp only [Bool.not_eq_true] at hzc
        simp only [hzc, Bool.false_and, Bool.xor_false, Bool.false_eq_true, if_false]
    · simp only [if_neg hwu, if_neg hwv]
      split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]

/-- Controlled swaps of a list of pairs. -/
def cswapL (c : ι) (l : List (ι × ι)) : List (Gate ι) := l.flatMap fun p => cswap c p.1 p.2

lemma listFn_cswapL (c : ι) : ∀ (l : List (ι × ι)), (∀ p ∈ l, p.1 ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2) →
    ∀ z : Bits ι, Circ.listFn (cswapL c l) z = if z c then Circ.listFn (swapL l) z else z
  | [], _, z => by simp [cswapL, swapL, Circ.listFn]
  | p :: l, hl, z => by
    have hp := hl p List.mem_cons_self
    have hl' : ∀ q ∈ l, q.1 ≠ q.2 ∧ c ≠ q.1 ∧ c ≠ q.2 := fun q hq =>
      hl q (List.mem_cons_of_mem _ hq)
    simp only [cswapL, swapL, List.flatMap_cons]
    rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply,
      listFn_cswap _ _ _ hp.1 hp.2.1 hp.2.2]
    by_cases hzc : z c
    · rw [if_pos hzc, if_pos hzc, listFn_swap3 _ _ hp.1]
      have := listFn_cswapL c l hl' (z ∘ Equiv.swap p.1 p.2)
      simp only [cswapL, swapL] at this
      rw [this, if_pos (by simp [Equiv.swap_apply_of_ne_of_ne hp.2.1 hp.2.2, hzc])]
    · rw [if_neg hzc, if_neg hzc]
      have := listFn_cswapL c l hl' z
      simp only [cswapL, swapL] at this
      rw [this, if_neg hzc]

lemma classical_cswapL (c : ι) (l : List (ι × ι)) : ∀ g ∈ cswapL c l, Circ.Classical g := by
  intro g hg
  simp only [cswapL, cswap, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨p, -, hg⟩ := hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma length_cswapL (c : ι) (l : List (ι × ι)) : (cswapL c l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [cswapL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]
    simp [cswap]
    ring

lemma cost_cswapL (c : ι) (l : List (ι × ι)) : ((cswapL c l).map Gate.cost).sum = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [cswapL, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    simp [cswap, Gate.cost]
    ring

end CSwap

/-! ### Register cells of a layout and their reversal -/

section Cells

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

/-- Reversal of the time slot of an event. -/
def πE (p : Fin n × E) : Fin n × E := (p.1.rev, p.2)

lemma πE_πE (p : Fin n × E) : πE (πE p) = p := by
  simp [πE]

/-- `πE` as an equivalence. -/
def πEquiv : Fin n × E ≃ Fin n × E := ⟨πE, πE, πE_πE, πE_πE⟩

/-- Register cells: (reference register?, event, position). -/
abbrev Cell (n : ℕ) (E : Type) (wE : E → ℕ) := Bool × Σ p : Fin n × E, Fin (wE p.2 + wE p.2)

/-- The wire of a cell. -/
def cellW (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (v : Cell n E wE) : T :=
  if v.1 then lay.R v.2.1 v.2.2 else lay.O v.2.1 v.2.2

/-- Reversal of a cell. -/
def πC (v : Cell n E wE) : Cell n E wE := (v.1, ⟨πE v.2.1, v.2.2⟩)

lemma sigma_πE (p : Fin n × E) (k : Fin (wE p.2 + wE p.2)) (hp : p.1.rev = p.1) :
    (⟨πE p, k⟩ : Σ p : Fin n × E, Fin (wE p.2 + wE p.2)) = ⟨p, k⟩ := by
  obtain ⟨t, r⟩ := p
  simp only at hp k ⊢
  unfold πE
  simp only
  rw [hp]

lemma πC_πC (v : Cell n E wE) : πC (πC v) = v := by
  obtain ⟨b, ⟨⟨t, r⟩, k⟩⟩ := v
  show (b, (⟨(t.rev.rev, r), k⟩ : Σ p : Fin n × E, Fin (wE p.2 + wE p.2))) = (b, ⟨(t, r), k⟩)
  rw [Fin.rev_rev]

lemma cellW_injective (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    Function.Injective (cellW (wE := wE) lay) := by
  rintro ⟨b, s⟩ ⟨b', s'⟩ h
  cases b <;> cases b' <;> simp only [cellW, Bool.false_eq_true, if_false, if_true] at h
  · exact congrArg (Prod.mk false) (lay.O_inj' h)
  · exact absurd h.symm (lay.R_ne_O' _ _ _ _)
  · exact absurd h (lay.R_ne_O' _ _ _ _)
  · exact congrArg (Prod.mk true) (lay.R_inj' h)

/-- Cells of the first half of the time slots. -/
abbrev LowC (n : ℕ) (E : Type) (wE : E → ℕ) :=
  {v : Cell n E wE // v.2.1.1 < v.2.1.1.rev}

lemma low_disjoint (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (v v' : LowC n E wE) :
    cellW lay v.1 ≠ cellW lay (πC v'.1) := by
  intro h
  have e := cellW_injective lay h
  have h1 := v.2
  have h2 := v'.2
  rw [e] at h1
  simp only [πC, πE, Fin.rev_rev] at h1
  omega

lemma low_inj_c (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    Function.Injective (fun v : LowC n E wE => cellW lay (πC v.1)) := by
  intro v v' h
  have e := cellW_injective lay h
  have : v.1 = v'.1 := by rw [← πC_πC v.1, e, πC_πC]
  exact Subtype.ext this

lemma low_inj_r (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    Function.Injective (fun v : LowC n E wE => cellW lay v.1) := by
  intro v v' h
  exact Subtype.ext (cellW_injective lay h)

/-- The swap pairs of a layout on its temporaries. -/
noncomputable def pairsT (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) : List (T × T) :=
  (Finset.univ.toList : List (LowC n E wE)).map fun v => (cellW lay v.1, cellW lay (πC v.1))

/-- The induced permutation of the temporaries. -/
noncomputable def τT (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (u : T) : T :=
  if h : ∃ v : Cell n E wE, cellW lay v = u then cellW lay (πC (Classical.choose h)) else u

lemma τT_cell (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (v : Cell n E wE) :
    τT lay (cellW lay v) = cellW lay (πC v) := by
  have h : ∃ v' : Cell n E wE, cellW lay v' = cellW lay v := ⟨v, rfl⟩
  unfold τT
  rw [dif_pos h]
  rw [cellW_injective lay (Classical.choose_spec h)]

lemma τT_not_cell (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (u : T)
    (hu : ¬ ∃ v : Cell n E wE, cellW lay v = u) : τT lay u = u := by
  unfold τT; rw [dif_neg hu]

lemma τT_invol (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (u : T) :
    τT lay (τT lay u) = u := by
  by_cases hu : ∃ v : Cell n E wE, cellW lay v = u
  · obtain ⟨v, rfl⟩ := hu
    rw [τT_cell, τT_cell, πC_πC]
  · rw [τT_not_cell lay u hu, τT_not_cell lay u hu]

/-- **The swaps realise `τT`.** -/
lemma listFn_swap_pairsT (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (z : Bits T) :
    Circ.listFn (swapL (pairsT lay)) z = z ∘ τT lay := by
  obtain ⟨h1, h2, h3⟩ := listFn_swapL (low_inj_r lay) (low_inj_c lay) (low_disjoint lay)
    (Finset.univ.toList : List (LowC n E wE)) (Finset.nodup_toList _) z
  funext u
  simp only [Function.comp_apply]
  by_cases hu : ∃ v : Cell n E wE, cellW lay v = u
  · obtain ⟨v, rfl⟩ := hu
    rw [τT_cell]
    rcases lt_trichotomy v.2.1.1 v.2.1.1.rev with hl | he | hg
    · exact h1 ⟨v, hl⟩ (Finset.mem_toList.2 (Finset.mem_univ _))
    · have hv : ∀ w ∈ (Finset.univ.toList : List (LowC n E wE)),
          cellW lay w.1 ≠ cellW lay v ∧ cellW lay (πC w.1) ≠ cellW lay v := by
        intro w _
        constructor
        · intro hw
          have := cellW_injective lay hw
          have h' := w.2
          rw [this] at h'
          omega
        · intro hw
          have := cellW_injective lay hw
          have h' := w.2
          rw [← πC_πC w.1, this] at h'
          simp only [πC, πE, Fin.rev_rev] at h'
          omega
      unfold pairsT
      rw [h3 _ hv]
      obtain ⟨b, ⟨p, k⟩⟩ := v
      simp only [πC]
      rw [sigma_πE p k he.symm]
    · have hlow : (πC v).2.1.1 < (πC v).2.1.1.rev := by
        simp only [πC, πE, Fin.rev_rev]; exact hg
      have := h2 ⟨πC v, hlow⟩ (Finset.mem_toList.2 (Finset.mem_univ _))
      simp only [πC_πC] at this
      exact this
  · rw [τT_not_cell lay u hu]
    apply h3
    intro w _
    exact ⟨fun hw => hu ⟨w.1, hw⟩, fun hw => hu ⟨πC w.1, hw⟩⟩

end Cells

/-! ### The routed resource input -/

section RouteRes

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ}
variable {T : Type} [Fintype T] [DecidableEq T]

lemma τT_R (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (p : Fin n × E)
    (k : Fin (wE p.2 + wE p.2)) : τT lay (lay.R p k) = lay.R (πE p) k :=
  τT_cell lay (true, ⟨p, k⟩)

lemma τT_O (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (p : Fin n × E)
    (k : Fin (wE p.2 + wE p.2)) : τT lay (lay.O p k) = lay.O (πE p) k :=
  τT_cell lay (false, ⟨p, k⟩)

lemma τT_injective (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    Function.Injective (τT lay) := fun a b h => by
  rw [← τT_invol lay a, h, τT_invol lay b]

lemma τT_surjective (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    Function.Surjective (τT lay) := fun u => ⟨τT lay u, τT_invol lay u⟩

lemma blockT_τ (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (p : Fin n × E) :
    (lay.blockT p).map (Gate.map (τT lay)) = lay.blockT (πE p) := by
  unfold ResLayoutG.blockT
  rw [List.map_append, ResLayoutG.hReg_map, ResLayoutG.cxReg_map]
  have hR : (τT lay ∘ lay.R p) = lay.R (πE p) := by funext k; exact τT_R lay p k
  have hO : (τT lay ∘ lay.O p) = lay.O (πE p) := by funext k; exact τT_O lay p k
  rw [hR, hO]
  rfl

lemma perm_map_πE :
    ((Finset.univ.toList : List (Fin n × E)).map πE).Perm Finset.univ.toList := by
  rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map
    (fun a b h => by rw [← πE_πE a, h, πE_πE])) (Finset.nodup_toList _)]
  intro p
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
  exact ⟨πE p, πE_πE p⟩

lemma liftOp_τT_bellT (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) :
    liftOp (τT lay) (Circ.listOp lay.bellT) = Circ.listOp lay.bellT := by
  rw [← Circ.listOp_map (τT_injective lay)]
  unfold ResLayoutG.bellT
  rw [List.map_flatMap]
  simp only [blockT_τ]
  have e : (Finset.univ.toList.flatMap fun p => lay.blockT (πE p)) =
      ((Finset.univ.toList : List (Fin n × E)).map πE).flatMap lay.blockT := by
    rw [List.flatMap_map]
    try rfl
  rw [e]
  exact listOp_flatMap_perm _ (fun a b h => lay.blockT_comm h) perm_map_πE

lemma bellT_τ_apply (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (u v : Bits T) :
    Circ.listOp lay.bellT (u ∘ τT lay) v = Circ.listOp lay.bellT u (v ∘ τT lay) := by
  have h := congrFun (congrFun (liftOp_τT_bellT lay) u) (v ∘ τT lay)
  rw [liftOp_apply (τT_injective lay)] at h
  rw [if_pos (show AgreeOff (τT lay) u (v ∘ τT lay) from
    fun k hk => absurd (τT_surjective lay k) hk)] at h
  have e : (v ∘ τT lay) ∘ τT lay = v := by
    funext k; simp [τT_invol]
  rw [e] at h
  exact h

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

/-- **The routing gates**: controlled swaps of the reversed registers. -/
noncomputable def routeG (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw) :
    List (Gate ((Lw ⊕ X) ⊕ T)) :=
  cswapL (Sum.inl (Sum.inl wa)) ((pairsT lay).map fun q => (Sum.inr q.1, Sum.inr q.2))

/-- The basis map of the routing gates. -/
noncomputable def σR (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw)
    (z : Bits ((Lw ⊕ X) ⊕ T)) : Bits ((Lw ⊕ X) ⊕ T) :=
  if z (Sum.inl (Sum.inl wa)) then Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ τT lay) else z

lemma swapL_mapInr (l : List (T × T)) :
    swapL (l.map fun q => ((Sum.inr q.1 : (Lw ⊕ X) ⊕ T), (Sum.inr q.2 : (Lw ⊕ X) ⊕ T))) =
      (swapL l).map (Gate.map Sum.inr) := by
  unfold swapL
  rw [List.flatMap_map, List.map_flatMap]
  rfl

lemma listOp_routeG (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw) :
    Circ.listOp (routeG (X := X) lay wa) = mono (σR lay wa) (fun _ => 1) := by
  unfold routeG
  rw [Circ.listOp_classical _ (classical_cswapL _ _)]
  congr 1
  funext z
  rw [listFn_cswapL]
  · unfold σR
    split_ifs
    · rw [swapL_mapInr, listFn_map Sum.inr_injective, listFn_swap_pairsT]
      funext v
      rcases v with v | v
      · exact Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)
      · exact Sum.inr_injective.extend_apply _ _ v
    · rfl
  · intro q hq
    simp only [List.mem_map, pairsT] at hq
    obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hq
    refine ⟨?_, by simp, by simp⟩
    intro h
    exact low_disjoint lay v v (Sum.inr_injective h)

lemma σR_invol (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw)
    (z : Bits ((Lw ⊕ X) ⊕ T)) : σR lay wa (σR lay wa z) = z := by
  unfold σR
  by_cases hz : z (Sum.inl (Sum.inl wa))
  · rw [if_pos hz]
    rw [if_pos (by simpa using hz)]
    funext v
    rcases v with v | v
    · rfl
    · simp [τT_invol]
  · rw [if_neg hz, if_neg hz]

lemma σR_inl (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw)
    (z : Bits ((Lw ⊕ X) ⊕ T)) : σR lay wa z ∘ Sum.inl = z ∘ Sum.inl := by
  unfold σR; split_ifs <;> rfl

/-- **Routing of the resource input.** -/
theorem resEmb_route (lay : ResLayoutG T (Fin n × E) (fun p => wE p.2)) (wa : Lw)
    (G : Bits Lw → Fin n → ∀ r : E, Matrix (Fin (wE r)) (Fin (wE r)) (ZMod 2)) :
    Circ.listOp (routeG (X := X) lay wa) *
        lay.resEmb (Sum.inl : Lw → Lw ⊕ X) (fun x p => G x p.1 p.2) =
      lay.resEmb Sum.inl (fun x p => G x (if x wa then p.1.rev else p.1) p.2) := by
  rw [listOp_routeG, ResLayoutG.resEmb_eq, ResLayoutG.resEmb_eq]
  -- (1) the selected phase
  have h1 : (mono (σR lay wa) (fun _ => 1) : Op ((Lw ⊕ X) ⊕ T)) *
      mono id (fun z => lay.selTheta (fun x p => G x p.1 p.2) (z ∘ Sum.inl ∘ Sum.inl)
        (z ∘ Sum.inr)) =
      mono id (fun z => lay.selTheta (fun x p => G x (if x wa then p.1.rev else p.1) p.2)
        (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inr)) * mono (σR lay wa) (fun _ => 1) := by
    rw [mono_mul_mono, mono_mul_mono]
    apply mono_congr
    · intro z
      simp only [Function.comp_apply, id, one_mul, mul_one]
      have hl : (σR lay wa z ∘ Sum.inl ∘ Sum.inl) = z ∘ Sum.inl ∘ Sum.inl := by
        rw [← Function.comp_assoc, σR_inl]; rfl
      rw [hl]
      unfold σR
      by_cases hz : z (Sum.inl (Sum.inl wa))
      · rw [if_pos hz]
        unfold ResLayoutG.selTheta
        congr 1
        rw [← Equiv.sum_comp (πEquiv (n := n) (E := E))]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hx : (z ∘ Sum.inl ∘ Sum.inl) wa = true := hz
        simp only [hx, if_true]
        show _ = Circ.zbil (G (z ∘ Sum.inl ∘ Sum.inl) p.1.rev p.2) _ _
        congr 1
        · funext i
          simp only [Function.comp_apply, Sum.elim_inr]
          rw [τT_O]
          rfl
        · funext i
          simp only [Function.comp_apply, Sum.elim_inr]
          rw [τT_O]
          rfl
      · rw [if_neg hz]
        have hx : (z ∘ Sum.inl ∘ Sum.inl) wa = false := by simpa using hz
        unfold ResLayoutG.selTheta
        simp only [hx, Bool.false_eq_true, if_false]
    · intro z _; rfl
  -- (2) the Bell preparation commutes with the routing
  have h2 : (mono (σR lay wa) (fun _ => 1) : Op ((Lw ⊕ X) ⊕ T)) *
      liftOp Sum.inr (Circ.listOp lay.bellT) =
      liftOp Sum.inr (Circ.listOp lay.bellT) * mono (σR lay wa) (fun _ => 1) := by
    ext z z'
    rw [mono_invol_mul_apply (σR_invol lay wa), mul_mono_apply, mul_one,
      liftOp_apply Sum.inr_injective, liftOp_apply Sum.inr_injective]
    have hag : ∀ a b : Bits ((Lw ⊕ X) ⊕ T),
        AgreeOff (Sum.inr : T → (Lw ⊕ X) ⊕ T) a b ↔ a ∘ Sum.inl = b ∘ Sum.inl := by
      intro a b
      constructor
      · intro hA; funext y; exact hA (.inl y) (by rintro ⟨q, hq⟩; cases hq)
      · intro hA v hv
        rcases v with y | x
        · exact congrFun hA y
        · exact absurd ⟨x, rfl⟩ hv
    simp only [hag, σR_inl]
    by_cases hzz : z ∘ Sum.inl = z' ∘ Sum.inl
    · rw [if_pos hzz, if_pos hzz]
      have hc : z (Sum.inl (Sum.inl wa)) = z' (Sum.inl (Sum.inl wa)) :=
        congrFun hzz (Sum.inl wa)
      unfold σR
      by_cases hz : z (Sum.inl (Sum.inl wa))
      · rw [if_pos hz, if_pos (hc ▸ hz)]
        simp only [Sum.elim_comp_inr]
        exact bellT_τ_apply lay _ _
      · rw [if_neg hz, if_neg (hc ▸ hz)]
    · rw [if_neg hzz, if_neg hzz]
  -- (3) the clean input is invariant
  have h3 : (mono (σR lay wa) (fun _ => 1) : Op ((Lw ⊕ X) ⊕ T)) * cleanEmb (Lw ⊕ X) T =
      cleanEmb (Lw ⊕ X) T := by
    rw [cleanEmb_eq, ← bemb, bemb_mul_bemb]
    congr 1
    funext y
    simp only [Function.comp_apply]
    rw [zeroExt_inl_eq]
    unfold σR
    split_ifs
    · funext v
      rcases v with v | v <;> rfl
    · rfl
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ (mono (σR lay wa) _),
    h2, Matrix.mul_assoc, Matrix.mul_assoc, h3, ← Matrix.mul_assoc]

end RouteRes

/-! ### Routing as a consumer transformation -/

lemma card_cells_le {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} :
    (Fintype.card (LowC n E wE) : ℝ) ≤ 4 * ∑ p : Fin n × E, (wE p.2 : ℝ) := by
  have h1 : Fintype.card (LowC n E wE) ≤ Fintype.card (Cell n E wE) := Fintype.card_subtype_le _
  have h2 : Fintype.card (Cell n E wE) = 2 * ∑ p : Fin n × E, (wE p.2 + wE p.2) := by
    simp [Cell, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_bool]
  have h3 : ((2 * ∑ p : Fin n × E, (wE p.2 + wE p.2) : ℕ) : ℝ) =
      4 * ∑ p : Fin n × E, (wE p.2 : ℝ) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  calc (Fintype.card (LowC n E wE) : ℝ) ≤ (Fintype.card (Cell n E wE) : ℝ) := by
        exact_mod_cast h1
    _ = 4 * ∑ p : Fin n × E, (wE p.2 : ℝ) := by rw [h2, h3]

/-- **Routing the resources of reversed time slots**, controlled by the label wire `wa`. -/
@[irreducible] noncomputable def LCons.route {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
    {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {wE : E → ℕ} (wa : Lw)
    (G : Bits Lw → Fin n → ∀ r : E, Matrix (Fin (wE r)) (Fin (wE r)) (ZMod 2))
    {M : Bits Lw → Op X} {tc wc sc : ℝ}
    (h : LCons Lw X (Fin n × E) (fun p => wE p.2)
      (fun x p => G x (if x wa then p.1.rev else p.1) p.2) M tc wc sc) :
    LCons Lw X (Fin n × E) (fun p => wE p.2) (fun x p => G x p.1 p.2) M
      (tc + 4 * ∑ p : Fin n × E, (wE p.2 : ℝ)) wc (sc + 12 * ∑ p : Fin n × E, (wE p.2 : ℝ)) := by
  obtain ⟨T, _, _, lay, c, hc, ht, hw, hd⟩ := h
  refine ⟨T, inferInstance, inferInstance, lay, (Circ.ofList (routeG (X := X) lay wa)).seq c,
    ?_, ?_, hw, ((Describes.ofList _).seq hd).mono ?_⟩
  · apply TransfersW.ofList_seq
    rw [resEmb_route]
    exact hc
  · rw [Circ.tcount_seq, Circ.tcount_ofList, routeG, cost_cswapL, List.length_map]
    have hl : (pairsT lay).length = Fintype.card (LowC n E wE) := by
      simp [pairsT]
    rw [hl]
    push_cast
    linarith [card_cells_le (n := n) (E := E) (wE := wE)]
  · rw [routeG, length_cswapL, List.length_map]
    have hl : (pairsT lay).length = Fintype.card (LowC n E wE) := by
      simp [pairsT]
    rw [hl]
    push_cast
    linarith [card_cells_le (n := n) (E := E) (wE := wE)]

end Node

end Graded
