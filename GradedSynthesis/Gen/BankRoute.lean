import GradedSynthesis.Gen.BankBenesD
import GradedSynthesis.Bank.Route

/-!
# Counted generation of the routing scatter of Lemma 6.2

A router `rt : Bank.Router R h` has `2^k ≥ h` intermediate positions and three neighbours
`rt.nbr r l` of every bank word `r`. Its gate list `rt.route` (one bit plane `b` at a time:
copies `cpG b`, the switch network `netG` of controlled swaps `fred`, the link Toffolis `lkT b`,
the network reversed, the copies again) is generated here on wire numbers, and so are its
settings for a destination list `ℓ : Fin h → Fin R`:

* the wires of the gadget (`Bank.RtW`: bank bits, source bits, intermediate bits, switch settings,
  link enables) are given by counted families `bankR r b`, `srcR j b`, `midR p` (on the ranks of
  the positions), `swR s` (on the ranks of the switches), `enR r l`; the neighbours by `nbrR r l`
  (the rank of `rt.nbr r l`); `RtW` gets an explicit ranking (`instRkRtW`, constructors in order);
* **`routeR_val`**: `routeR` computes `rt.route.map (Gate.map f)` for every numbering `f`
  computed by the families; the same for `fred`, `cpG`, `lkT`, `netG`, `planeG`; costs in
  **`routeR_cost_le`**;
* the settings: `checkR` runs the counted routing checker (`check`, `checkR_val`); **`asgR`** is an
  explicit counted decision of the tested property `Router.Asg` (which the project decides
  classically), agreeing with it (`asgR_val`, from `Router.check_isSome_iff`); `permR` computes
  the table of `Router.perm` (`extPerm`), `swSetR` the table of the switch settings
  `Router.swSet` (`setD`), `enSetR` the table of the link enables `Router.enSet`
  (**`swSetR_val`**, **`enSetR_val`**), with cost bounds.
-/

namespace Graded

namespace Gen

namespace Bank

open Exec Graded.Bank

/-! ### Explicit ranking of the wires of the gadget -/

/-- The wires of the routing gadget as a sum of explicit finite types, constructor by
constructor. -/
def rtwE (R h q k : ℕ) : RtW R h q k ≃
    (Fin R × Fin q) ⊕ ((Fin h × Fin q) ⊕ ((Fin k → Bool) ⊕ (SwI k ⊕ (Fin R × Fin 3)))) where
  toFun
    | .bank r b => .inl (r, b)
    | .src j b => .inr (.inl (j, b))
    | .mid p => .inr (.inr (.inl p))
    | .sw s => .inr (.inr (.inr (.inl s)))
    | .en r l => .inr (.inr (.inr (.inr (r, l))))
  invFun
    | .inl (r, b) => .bank r b
    | .inr (.inl (j, b)) => .src j b
    | .inr (.inr (.inl p)) => .mid p
    | .inr (.inr (.inr (.inl s))) => .sw s
    | .inr (.inr (.inr (.inr (r, l)))) => .en r l
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨r, b⟩ | ⟨j, b⟩ | p | s | ⟨r, l⟩ <;> rfl

/-- **The explicit ranking of the wires of the routing gadget**: bank bits, source bits,
intermediate bits, switch settings, link enables, each block in the order of its indices. -/
instance instRkRtW (R h q k : ℕ) : Rk (RtW R h q k) := Rk.ofEquiv (rtwE R h q k)

lemma rk_rtw_bank {R h q k : ℕ} (r : Fin R) (b : Fin q) :
    ((Rk.rk (RtW.bank r b : RtW R h q k) : Fin (Rk.card (RtW R h q k))) : ℕ) = b + q * r := rfl

lemma rk_rtw_src {R h q k : ℕ} (j : Fin h) (b : Fin q) :
    ((Rk.rk (RtW.src j b : RtW R h q k) : Fin (Rk.card (RtW R h q k))) : ℕ) =
      R * q + (b + q * j) := rfl

lemma rk_rtw_mid {R h q k : ℕ} (p : Fin k → Bool) :
    ((Rk.rk (RtW.mid p : RtW R h q k) : Fin (Rk.card (RtW R h q k))) : ℕ) =
      R * q + (h * q + Rk.rk p) := rfl

lemma rk_rtw_sw {R h q k : ℕ} (s : SwI k) :
    ((Rk.rk (RtW.sw s : RtW R h q k) : Fin (Rk.card (RtW R h q k))) : ℕ) =
      R * q + (h * q + (2 ^ k + Rk.rk s)) := rfl

lemma rk_rtw_en {R h q k : ℕ} (r : Fin R) (l : Fin 3) :
    ((Rk.rk (RtW.en r l : RtW R h q k) : Fin (Rk.card (RtW R h q k))) : ℕ) =
      R * q + (h * q + (2 ^ k + (Rk.card (SwI k) + (l + 3 * r)))) := rfl

/-! ### Positions of the router -/

/-- **The numbering `posE` of the intermediate positions is the rank.** -/
lemma posE_val {R h : ℕ} (rt : Router R h) (v : Fin rt.k → Bool) :
    ((rt.posE v : Fin (2 ^ rt.k)) : ℕ) = Rk.rk v :=
  posIdx_val rt.k v

/-- **Source `j` is copied to the position of rank `j`.** -/
lemma rk_src0 {R h : ℕ} (rt : Router R h) (j : Fin h) :
    ((Rk.rk (rt.src0 j) : Fin (Rk.card (Fin rt.k → Bool))) : ℕ) = j :=
  rk_posIdx_symm rt.k _

/-! ### The gate lists -/

/-- **The counted controlled swap** `Bank.fred` (its three cells are charged by the enclosing
concatenation). -/
def fredR (c x y : ℕ) : Cnt (List (Gate ℕ)) := pure (fred c x y)

lemma fred_map {ι : Type*} (f : ι → ℕ) (c x y : ι) :
    (fred c x y).map (Gate.map f) = fred (f c) (f x) (f y) := rfl

/-- **The counted switch network on the intermediate wires** (`Router.netG`). -/
def netGR (k : ℕ) (swR midR : ℕ → Cnt ℕ) : Cnt (List (Gate ℕ)) := do
  let L ← netR k swR midR
  flatMapC (fun s => fredR s.1 s.2.1 s.2.2) L

/-- **The counted network relabelled.** -/
theorem netGR_val {R h q : ℕ} (rt : Router R h) (f : RtW R h q rt.k → ℕ)
    (swR midR : ℕ → Cnt ℕ) (hsw : ∀ s : SwI rt.k, (swR (Rk.rk s)).val = f (RtW.sw s))
    (hmid : ∀ p : Fin rt.k → Bool, (midR (Rk.rk p)).val = f (RtW.mid p)) :
    (netGR rt.k swR midR).val = rt.netG.map (Gate.map f) := by
  simp only [netGR, val_bind, flatMapC_val]
  rw [netR_val rt.k (fun s => f (RtW.sw s)) (fun p => f (RtW.mid p)) swR midR hsw hmid,
    Router.netG, List.flatMap_map, List.map_flatMap]
  rfl

lemma length_netGR (k : ℕ) (swR midR : ℕ → Cnt ℕ) :
    (netGR k swR midR).val.length = 3 * (k * 2 ^ k) := by
  simp only [netGR, val_bind, length_flatMapC_val, fredR, val_pure, fred, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, length_netR, smul_eq_mul]
  ring

/-- **The counted copies of plane `b`** (`Router.cpG`): source `j` into the position of rank
`j`. -/
def cpGR (h : ℕ) (srcR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ) (b : ℕ) : Cnt (List (Gate ℕ)) := do
  let js ← Gen.rangeC h
  mapC (fun j => do
    let c ← srcR j b
    let t ← midR j
    pure (Gate.cnot c t)) js

theorem cpGR_val {R h q : ℕ} (rt : Router R h) (f : RtW R h q rt.k → ℕ)
    (srcR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ)
    (hsrc : ∀ (j : Fin h) (b : Fin q), (srcR j b).val = f (RtW.src j b))
    (hmid : ∀ p : Fin rt.k → Bool, (midR (Rk.rk p)).val = f (RtW.mid p)) (b : Fin q) :
    (cpGR h srcR midR b).val = (rt.cpG b).map (Gate.map f) := by
  simp only [cpGR, val_bind, mapC_val, rangeC_val', Router.cpG, List.map_map]
  rw [map_range_eq]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, val_pure, hsrc j b, Gate.map]
  rw [← rk_src0 rt j, hmid]

lemma length_cpGR (h : ℕ) (srcR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ) (b : ℕ) :
    (cpGR h srcR midR b).val.length = h := by
  simp [cpGR, rangeC_val']

/-- **The counted link Toffolis of plane `b`** (`Router.lkT`): `(enable, linked intermediate bit,
bank bit)` for every bank word and link. -/
def lkTR (R : ℕ) (nbrR enR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ) (bankR : ℕ → ℕ → Cnt ℕ) (b : ℕ) :
    Cnt (List (ℕ × ℕ × ℕ)) := do
  let rs ← Gen.rangeC R
  flatMapC (fun r => mapC (fun l => do
    let a ← enR r l
    let p ← nbrR r l
    let x ← midR p
    let y ← bankR r b
    pure (a, x, y)) [0, 1, 2]) rs

theorem lkTR_val {R h q : ℕ} (rt : Router R h) (f : RtW R h q rt.k → ℕ)
    (nbrR enR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ) (bankR : ℕ → ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hen : ∀ (r : Fin R) (l : Fin 3), (enR r l).val = f (RtW.en r l))
    (hmid : ∀ p : Fin rt.k → Bool, (midR (Rk.rk p)).val = f (RtW.mid p))
    (hbank : ∀ (r : Fin R) (b : Fin q), (bankR r b).val = f (RtW.bank r b)) (b : Fin q) :
    (lkTR R nbrR enR midR bankR b).val =
      (rt.lkT b).map fun g => (f g.1, f g.2.1, f g.2.2) := by
  simp only [lkTR, val_bind, flatMapC_val, mapC_val, rangeC_val', Router.lkT, List.map_flatMap]
  rw [← map_val_finRange, List.flatMap_map]
  refine List.flatMap_congr fun r _ => ?_
  rw [← Matching.map_val_finRange_three]
  simp only [List.map_map]
  have e : ([0, 1, 2] : List (Fin 3)) = List.finRange 3 := rfl
  rw [e]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, val_pure, hen r l, hnbr r l, hmid, hbank r b]

lemma length_lkTR (R : ℕ) (nbrR enR : ℕ → ℕ → Cnt ℕ) (midR : ℕ → Cnt ℕ)
    (bankR : ℕ → ℕ → Cnt ℕ) (b : ℕ) : (lkTR R nbrR enR midR bankR b).val.length = 3 * R := by
  simp only [lkTR, val_bind, length_flatMapC_val, mapC_val, List.length_map, List.length_cons,
    List.length_nil, rangeC_val', List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul]
  ring

/-- **One counted bit plane** (`Router.planeG`): copies, network, link Toffolis, network
reversed, copies. -/
def planeGR (R h k : ℕ) (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ) (midR swR : ℕ → Cnt ℕ) (b : ℕ) :
    Cnt (List (Gate ℕ)) := do
  let c ← cpGR h srcR midR b
  let n ← netGR k swR midR
  let t ← lkTR R nbrR enR midR bankR b
  let tg ← mapC (fun g => pure (Circ.tofOf g)) t
  let nr ← revC n
  let a₁ ← appendC c n
  let a₂ ← appendC a₁ tg
  let a₃ ← appendC a₂ nr
  appendC a₃ c

theorem planeGR_val {R h q : ℕ} (rt : Router R h) (f : RtW R h q rt.k → ℕ)
    (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ) (midR swR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hbank : ∀ (r : Fin R) (b : Fin q), (bankR r b).val = f (RtW.bank r b))
    (hsrc : ∀ (j : Fin h) (b : Fin q), (srcR j b).val = f (RtW.src j b))
    (hmid : ∀ p : Fin rt.k → Bool, (midR (Rk.rk p)).val = f (RtW.mid p))
    (hsw : ∀ s : SwI rt.k, (swR (Rk.rk s)).val = f (RtW.sw s))
    (hen : ∀ (r : Fin R) (l : Fin 3), (enR r l).val = f (RtW.en r l)) (b : Fin q) :
    (planeGR R h rt.k nbrR bankR srcR enR midR swR b).val = (rt.planeG b).map (Gate.map f) := by
  simp only [planeGR, val_bind, appendC_val, revC_val, mapC_val, val_pure]
  rw [cpGR_val rt f srcR midR hsrc hmid b, netGR_val rt f swR midR hsw hmid,
    lkTR_val rt f nbrR enR midR bankR hnbr hen hmid hbank b]
  simp only [Router.planeG, List.map_append, List.map_reverse, List.map_map]
  rfl

lemma length_planeGR (R h k : ℕ) (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ) (midR swR : ℕ → Cnt ℕ)
    (b : ℕ) : (planeGR R h k nbrR bankR srcR enR midR swR b).val.length =
      2 * h + 6 * (k * 2 ^ k) + 3 * R := by
  simp only [planeGR, val_bind, appendC_val, revC_val, mapC_val, List.length_append,
    List.length_reverse, List.length_map, length_cpGR, length_netGR, length_lkTR]
  ring

/-- **The counted routing scatter** (`Router.route`): all bit planes. -/
def routeR (R h q k : ℕ) (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ) (midR swR : ℕ → Cnt ℕ) :
    Cnt (List (Gate ℕ)) := do
  let bs ← Gen.rangeC q
  flatMapC (planeGR R h k nbrR bankR srcR enR midR swR) bs

/-- **The routing scatter relabelled by `f`** (Lemma 6.2). -/
theorem routeR_val {R h q : ℕ} (rt : Router R h) (f : RtW R h q rt.k → ℕ)
    (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ) (midR swR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (hbank : ∀ (r : Fin R) (b : Fin q), (bankR r b).val = f (RtW.bank r b))
    (hsrc : ∀ (j : Fin h) (b : Fin q), (srcR j b).val = f (RtW.src j b))
    (hmid : ∀ p : Fin rt.k → Bool, (midR (Rk.rk p)).val = f (RtW.mid p))
    (hsw : ∀ s : SwI rt.k, (swR (Rk.rk s)).val = f (RtW.sw s))
    (hen : ∀ (r : Fin R) (l : Fin 3), (enR r l).val = f (RtW.en r l)) :
    (routeR R h q rt.k nbrR bankR srcR enR midR swR).val = rt.route.map (Gate.map f) := by
  simp only [routeR, val_bind, flatMapC_val, rangeC_val', Router.route, List.map_flatMap]
  rw [← map_val_finRange, List.flatMap_map]
  refine List.flatMap_congr fun b _ => ?_
  exact planeGR_val rt f nbrR bankR srcR enR midR swR hnbr hbank hsrc hmid hsw hen b

lemma length_routeR (R h q k : ℕ) (nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ)
    (midR swR : ℕ → Cnt ℕ) : (routeR R h q k nbrR bankR srcR enR midR swR).val.length =
      q * (2 * h + 6 * (k * 2 ^ k) + 3 * R) := by
  simp only [routeR, val_bind, length_flatMapC_val, length_planeGR, List.map_const',
    List.sum_replicate, rangeC_val', List.length_range, smul_eq_mul]

/-! ### Costs of the gate lists -/

section Cost

variable {Z c : ℕ}

lemma cpGR_cost_le {h : ℕ} {srcR : ℕ → ℕ → Cnt ℕ} {midR : ℕ → Cnt ℕ} {b : ℕ}
    (hh : h < 2 ^ Z) (hs : ∀ j, j < h → (srcR j b).cost ≤ c) (hm : ∀ j, j < h → (midR j).cost ≤ c) :
    (cpGR h srcR midR b).cost ≤ h * (cB Z + 2 * c + 1) := by
  simp only [cpGR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hh)
    (mapC_cost_le _ (List.range h) (B := 2 * c) fun j hj => ?_)) ?_
  · rw [List.mem_range] at hj
    simp only [cost_bind, cost_pure]
    have := hs j hj
    have := hm j hj
    omega
  · rw [List.length_range]
    nlinarith

lemma netGR_cost_le {k : ℕ} {swR midR : ℕ → Cnt ℕ} (hZ : 2 * k ≤ Z)
    (hs : ∀ r, r < k * 2 ^ k → (swR r).cost ≤ c) (hm : ∀ r, r < 2 ^ k → (midR r).cost ≤ c) :
    (netGR k swR midR).cost ≤ k * 2 ^ k * (3 * c + 6 * (k + 1) * (cB Z + 1) + 4) := by
  simp only [netGR, cost_bind]
  have c1 := netR_cost_le k swR midR c c hZ hs hm
  have c2 := flatMapC_cost_le (fun s => fredR s.1 s.2.1 s.2.2) (netR k swR midR).val (B := 4)
    fun s _ => by simp [fredR, fred]
  rw [length_netR] at c2
  nlinarith

lemma lkTR_cost_le {R : ℕ} {nbrR enR bankR : ℕ → ℕ → Cnt ℕ} {midR : ℕ → Cnt ℕ} {b : ℕ}
    (hR : R < 2 ^ Z) (hn : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c)
    (hnv : ∀ r l, r < R → l < 3 → (midR (nbrR r l).val).cost ≤ c)
    (he : ∀ r l, r < R → l < 3 → (enR r l).cost ≤ c) (hb : ∀ r, r < R → (bankR r b).cost ≤ c) :
    (lkTR R nbrR enR midR bankR b).cost ≤ R * (cB Z + 12 * c + 7) := by
  simp only [lkTR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hR)
    (flatMapC_cost_le _ (List.range R) (B := 12 * c + 7) fun r hr => ?_)) ?_
  · rw [List.mem_range] at hr
    have := mapC_cost_le (fun l => do
      let a ← enR r l
      let p ← nbrR r l
      let x ← midR p
      let y ← bankR r b
      pure (a, x, y) : ℕ → Cnt (ℕ × ℕ × ℕ)) [0, 1, 2] (B := 4 * c) fun l hl => by
        have hl3 : l < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega
        simp only [cost_bind, cost_pure]
        have := hn r l hr hl3
        have := hnv r l hr hl3
        have := he r l hr hl3
        have := hb r hr
        omega
    simp only [List.length_cons, List.length_nil] at this
    simp only [mapC_val, List.length_map, List.length_cons, List.length_nil]
    omega
  · rw [List.length_range]
    nlinarith

/-- The cost bound of one plane. -/
def planeB (R h k Z c : ℕ) : ℕ := (h + R + k * 2 ^ k + 1) * (12 * c + 6 * (k + 1) * (cB Z + 1) + 20)

lemma planeGR_cost_le {R h k : ℕ} {nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ} {midR swR : ℕ → Cnt ℕ}
    {b : ℕ} (hR : R < 2 ^ Z) (hh : h < 2 ^ Z) (hhk : h ≤ 2 ^ k) (hZ : 2 * k ≤ Z)
    (hn : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c)
    (hnv : ∀ r l, r < R → l < 3 → (nbrR r l).val < 2 ^ k)
    (hb : ∀ r, r < R → (bankR r b).cost ≤ c) (hs : ∀ j, j < h → (srcR j b).cost ≤ c)
    (he : ∀ r l, r < R → l < 3 → (enR r l).cost ≤ c) (hm : ∀ p, p < 2 ^ k → (midR p).cost ≤ c)
    (hw : ∀ s, s < k * 2 ^ k → (swR s).cost ≤ c) :
    (planeGR R h k nbrR bankR srcR enR midR swR b).cost ≤ planeB R h k Z c := by
  have c1 := cpGR_cost_le (b := b) (srcR := srcR) (midR := midR) hh hs
    (fun j hj => hm j (by omega))
  have c2 := netGR_cost_le (c := c) hZ hw hm
  have c3 := lkTR_cost_le (b := b) (enR := enR) (bankR := bankR) hR hn
    (fun r l hr hl => hm _ (hnv r l hr hl)) he hb
  simp only [planeGR, cost_bind, appendC_cost, appendC_val, revC_cost, revC_val, mapC_val,
    List.length_map, List.length_reverse, List.length_append, length_cpGR, length_netGR,
    length_lkTR]
  have c4 := mapC_cost_le (fun g => (pure (Circ.tofOf g) : Cnt (Gate ℕ)))
    (lkTR R nbrR enR midR bankR b).val (B := 0) fun _ _ => le_refl _
  rw [length_lkTR] at c4
  unfold planeB
  generalize k * 2 ^ k = K at *
  generalize cB Z = B at *
  nlinarith [Nat.zero_le (h * c), Nat.zero_le (R * c), Nat.zero_le (K * c), Nat.zero_le (h * B),
    Nat.zero_le (R * B), Nat.zero_le (K * (k + 1) * (B + 1)), Nat.zero_le ((k + 1) * (B + 1)),
    Nat.zero_le (h * ((k + 1) * (B + 1))), Nat.zero_le (R * ((k + 1) * (B + 1)))]

/-- **The cost of the counted routing scatter**: `q` planes. -/
theorem routeR_cost_le {R h q k : ℕ} {nbrR bankR srcR enR : ℕ → ℕ → Cnt ℕ}
    {midR swR : ℕ → Cnt ℕ} (hR : R < 2 ^ Z) (hh : h < 2 ^ Z) (hq : q < 2 ^ Z) (hhk : h ≤ 2 ^ k)
    (hZ : 2 * k ≤ Z) (hn : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ c)
    (hnv : ∀ r l, r < R → l < 3 → (nbrR r l).val < 2 ^ k)
    (hb : ∀ r b, r < R → b < q → (bankR r b).cost ≤ c)
    (hs : ∀ j b, j < h → b < q → (srcR j b).cost ≤ c)
    (he : ∀ r l, r < R → l < 3 → (enR r l).cost ≤ c) (hm : ∀ p, p < 2 ^ k → (midR p).cost ≤ c)
    (hw : ∀ s, s < k * 2 ^ k → (swR s).cost ≤ c) :
    (routeR R h q k nbrR bankR srcR enR midR swR).cost ≤
      q * (cB Z + planeB R h k Z c + 2 * h + 6 * (k * 2 ^ k) + 3 * R + 1) := by
  simp only [routeR, cost_bind, rangeC_val']
  refine le_trans (Nat.add_le_add (rangeC_cost_le' hq)
    (flatMapC_cost_le _ (List.range q)
      (B := planeB R h k Z c + (2 * h + 6 * (k * 2 ^ k) + 3 * R + 1)) fun b hb' => ?_)) ?_
  · rw [List.mem_range] at hb'
    rw [length_planeGR]
    have := planeGR_cost_le (b := b) hR hh hhk hZ hn hnv (fun r hr => hb r b hr hb')
      (fun j hj => hs j b hj hb') he hm hw
    omega
  · rw [List.length_range]
    nlinarith

end Cost

/-! ### The settings of a destination list -/

section Settings

variable {R h : ℕ}

/-- **The counted routing checker of one destination list** (`Router.check`): the counted
matching on the links `rt.nbr (ℓ j) l`. -/
def checkR (h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ) : Cnt (Option (List ℕ)) :=
  Matching.solveR h fun j l => do
    let r ← ℓR j
    nbrR r l

theorem checkR_val (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) :
    (checkR h nbrR ℓR).val =
      (rt.check ℓ).map fun lk => (List.finRange h).map fun j => (lk j : ℕ) := by
  unfold checkR Router.check
  exact Matching.solveR_val (fun j l => rt.nbr (ℓ j) l) (rk_injective_pos rt.k) _
    (fun j l => by simp only [val_bind, hℓ j, hnbr])

/-- **An explicit counted decision of the tested property** `Router.Asg ℓ` (decided classically
in `Route.lean`): the routing checker succeeds. -/
def asgR (h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ) : Cnt Bool := do
  let r ← checkR h nbrR ℓR
  pure r.isSome

/-- **The counted decision agrees with the tested property.** -/
theorem asgR_val (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) :
    (asgR h nbrR ℓR).val = decide (rt.Asg ℓ) := by
  simp only [asgR, val_bind, val_pure, checkR_val rt nbrR ℓR hnbr ℓ hℓ, Option.isSome_map]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact rt.check_isSome_iff ℓ

/-- The links of a list with the tested property, as numbers. -/
lemma checkR_val_lk (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hA : rt.Asg ℓ) :
    (checkR h nbrR ℓR).val = some ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ)) := by
  rw [checkR_val rt nbrR ℓR hnbr ℓ hℓ, rt.check_eq_lk ℓ hA]
  rfl

/-- **The counted permutation of a list** (`Router.perm`): the explicit extension of
`src0 j ↦ rt.nbr (ℓ j) (lk j)`, from the links `lkL`. -/
def permR (k h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ) (lkL : List ℕ) : Cnt (List ℕ) := do
  let n ← pow2C k
  extPermR n h (fun j => pure j) (fun j => do
    let l ← nthC 0 lkL j
    let r ← ℓR j
    nbrR r l)

theorem permR_val (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hA : rt.Asg ℓ) :
    (permR rt.k h nbrR ℓR ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ))).val =
      tblE (rt.perm ℓ hA) := by
  simp only [permR, val_bind, pow2C_val]
  exact extPermR_val (β := Fin rt.k → Bool) rt.src0 (fun j => rt.nbr (ℓ j) (rt.lk ℓ hA j)) _ _
    (fun j => by simp only [val_pure]; exact (rk_src0 rt j).symm)
    (fun j => by simp only [val_bind, nthC_val, getD_map_finRange, hℓ j, hnbr])

/-- **The counted switch settings of a list** (`Router.swSet`): the settings computed by
`setD` for the permutation of the list if the checker succeeds, all off otherwise; as the
table on the switches in increasing rank. -/
def swSetR (k h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ) : Cnt (List Bool) := do
  let ck ← checkR h nbrR ℓR
  match ck with
  | some lkL => do
    let tbl ← permR k h nbrR ℓR lkL
    setDR k tbl
  | none => do
    let n ← pow2C k
    let m ← mulC k n
    replC m false

/-- **The counted switch settings are the table of `Router.swSet`.** -/
theorem swSetR_val (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) :
    (swSetR rt.k h nbrR ℓR).val = tabE (SwI rt.k) (rt.swSet ℓ) := by
  by_cases hA : rt.Asg ℓ
  · simp only [swSetR, val_bind]
    rw [checkR_val_lk rt nbrR ℓR hnbr ℓ hℓ hA]
    simp only [val_bind]
    rw [permR_val rt nbrR ℓR hnbr ℓ hℓ hA, setDR_val]
    refine tabE_congr fun s => ?_
    rw [Router.swSet, dif_pos hA]
  · have hc : (checkR h nbrR ℓR).val = none := by
      rw [checkR_val rt nbrR ℓR hnbr ℓ hℓ]
      have : rt.check ℓ = none := by
        rw [← Option.not_isSome_iff_eq_none, rt.check_isSome_iff]
        exact hA
      rw [this]
      rfl
    simp only [swSetR, val_bind, hc, pow2C_val, mulC_val, replC_val]
    have e : tabE (SwI rt.k) (rt.swSet ℓ) = tabE (SwI rt.k) fun _ => false :=
      tabE_congr fun s => by rw [Router.swSet, dif_neg hA]
    rw [e, tabE, List.ofFn_const, card_rk_SwI]

/-- **The counted link enables of a list** (`Router.enSet`): for every bank word `r` and link
`l` (row-major), whether some destination `j` has `ℓ j = r` and link `l`. -/
def enSetR (R h : ℕ) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ) : Cnt (List Bool) := do
  let ck ← checkR h nbrR ℓR
  match ck with
  | some lkL => do
    let rs ← Gen.rangeC R
    let js ← Gen.rangeC h
    flatMapC (fun r => mapC (fun l => anyC (fun j => do
      let x ← ℓR j
      let c₁ ← eqN x r
      if c₁ then do
        let y ← nthC 0 lkL j
        eqN y l
      else pure false) js) [0, 1, 2]) rs
  | none => do
    let m ← mulC 3 R
    replC m false

/-- **The counted link enables are the table of `Router.enSet`** (on `Fin R × Fin 3`, in
increasing rank). -/
theorem enSetR_val (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) :
    (enSetR R h nbrR ℓR).val = tabE (Fin R × Fin 3) fun p => rt.enSet ℓ p.1 p.2 := by
  rw [tabE_eq_map_list, Enum.list_prod]
  simp only [Enum.list_fin, List.map_flatMap, List.map_map]
  by_cases hA : rt.Asg ℓ
  · simp only [enSetR, val_bind]
    rw [checkR_val_lk rt nbrR ℓR hnbr ℓ hℓ hA]
    simp only [val_bind, flatMapC_val, mapC_val, rangeC_val']
    rw [← map_val_finRange R, List.flatMap_map]
    refine List.flatMap_congr fun r _ => ?_
    rw [← Matching.map_val_finRange_three, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, anyC_val, Router.enSet, dif_pos hA]
    rw [← map_val_finRange h, List.any_map]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨j, -, hj⟩
      simp only [Function.comp_apply, val_bind, hℓ j, eqN_val] at hj
      by_cases hr : ((ℓ j : Fin R) : ℕ) = r
      · simp only [hr, decide_true, if_true, val_bind, nthC_val, getD_map_finRange, eqN_val,
          decide_eq_true_eq] at hj
        exact ⟨j, Fin.ext hr, Fin.ext hj⟩
      · simp [hr] at hj
    · rintro ⟨j, hj, hl⟩
      refine ⟨j, List.mem_finRange j, ?_⟩
      simp only [Function.comp_apply, val_bind, hℓ j, eqN_val, hj, decide_true, if_true,
        nthC_val, getD_map_finRange, hl]
  · have hc : (checkR h nbrR ℓR).val = none := by
      rw [checkR_val rt nbrR ℓR hnbr ℓ hℓ]
      have : rt.check ℓ = none := by
        rw [← Option.not_isSome_iff_eq_none, rt.check_isSome_iff]
        exact hA
      rw [this]
      rfl
    simp only [enSetR, val_bind, hc, mulC_val, replC_val, Router.enSet, dif_neg hA]
    symm
    rw [List.eq_replicate_iff]
    constructor
    · simp [List.length_flatMap, mul_comm]
    · intro b hb
      simp only [List.mem_flatMap, List.mem_map] at hb
      obtain ⟨_, _, _, _, rfl⟩ := hb
      rfl

/-! ### Costs of the settings -/

section SetCost

variable {Z cl cn : ℕ}

/-- The cost of the counted checker of a list: `h + 1` and the positions below `2^Z`, list
entries of cost at most `cl`, neighbours of cost at most `cn`. -/
theorem checkR_cost_le (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hh : h + 1 < 2 ^ Z)
    (hk : rt.k ≤ Z) (hlc : ∀ j, j < h → (ℓR j).cost ≤ cl)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ cn) :
    (checkR h nbrR ℓR).cost ≤ 120 * (h + 1) ^ 4 * (h + 1 + cB Z + (cl + cn)) := by
  unfold checkR
  refine Matching.solveR_cost_le (fun j l => rt.nbr (ℓ j) l) (rk_injective_pos rt.k) _
    (fun j l => by simp only [val_bind, hℓ j, hnbr]) hh (fun u l => ?_) (fun u l hu hl => ?_)
  · exact lt_of_lt_of_le (rk_bits_lt _) (Nat.pow_le_pow_right (by norm_num) hk)
  · simp only [cost_bind]
    have h1 := hlc u hu
    have h2 := hℓ ⟨u, hu⟩
    simp only at h2
    have h3 := hnc (ℓR u).val l (by rw [h2]; exact (ℓ ⟨u, hu⟩).isLt) hl
    omega

lemma asgR_cost_le (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hh : h + 1 < 2 ^ Z)
    (hk : rt.k ≤ Z) (hlc : ∀ j, j < h → (ℓR j).cost ≤ cl)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ cn) :
    (asgR h nbrR ℓR).cost ≤ 120 * (h + 1) ^ 4 * (h + 1 + cB Z + (cl + cn)) := by
  simp only [asgR, cost_bind, cost_pure, add_zero]
  exact checkR_cost_le rt nbrR ℓR hnbr ℓ hℓ hh hk hlc hnc

/-- The cost of the counted permutation of a list. -/
theorem permR_cost_le (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hA : rt.Asg ℓ)
    (hkZ : rt.k + 1 ≤ Z) (hh : h < 2 ^ Z) (hlc : ∀ j, j < h → (ℓR j).cost ≤ cl)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ cn) :
    (permR rt.k h nbrR ℓR ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ))).cost ≤
      rt.k * cB Z + ((2 ^ rt.k + h) * cB Z +
        h * (h + cl + cn + 2 ^ rt.k * (2 * cB Z + 2) + 1)) := by
  have hP : 2 ^ rt.k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hhk := rt.hh
  have c1 := pow2C_cost_le rt.k
  have c1' : rt.k * cB (rt.k + 1) ≤ rt.k * cB Z := Nat.mul_le_mul_left _ (cB_mono hkZ)
  simp only [permR, cost_bind, pow2C_val]
  have c2 := extPermR_cost_le (Z := Z) (n := 2 ^ rt.k) (h := h) (cf := 0) (cg := h + cl + cn)
    (fR := fun j => pure j) (gR := fun j => do
      let l ← nthC 0 ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ)) j
      let r ← ℓR j
      nbrR r l) hP hh (fun j hj => by
        refine ⟨by simp only [val_pure]; omega, ?_, by simp, ?_⟩
        · simp only [val_bind, nthC_val]
          rw [show j = ((⟨j, hj⟩ : Fin h) : ℕ) from rfl, getD_map_finRange, hℓ ⟨j, hj⟩, hnbr]
          exact lt_of_lt_of_le (rk_bits_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · simp only [cost_bind]
          have e1 := nthC_cost_le 0 ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ)) j
          have e2 := hlc j hj
          have hv : (nthC 0 ((List.finRange h).map fun j => (rt.lk ℓ hA j : ℕ)) j).val < 3 := by
            simp only [nthC_val]
            rw [show j = ((⟨j, hj⟩ : Fin h) : ℕ) from rfl, getD_map_finRange]
            exact (rt.lk ℓ hA _).isLt
          have hr : (ℓR j).val < R := by
            rw [show j = ((⟨j, hj⟩ : Fin h) : ℕ) from rfl, hℓ]; exact (ℓ _).isLt
          have e3 := hnc _ _ hr hv
          omega)
  linarith

/-- The cost bound of the counted switch settings of a list. -/
def swSetB (h k Z cl cn : ℕ) : ℕ :=
  120 * (h + 1) ^ 4 * (h + 1 + cB Z + (cl + cn)) + (k * cB Z + ((2 ^ k + h) * cB Z +
    h * (h + cl + cn + 2 ^ k * (2 * cB Z + 2) + 1))) + 800 * 2 ^ k * (2 ^ k + 1) ^ 5 * (cB Z + 1) +
    (k * cB Z + cB Z + k * 2 ^ k * (cB Z + 1))

/-- **The cost of the counted switch settings of a list.** -/
theorem swSetR_cost_le (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hh : h + 1 < 2 ^ Z)
    (hkZ : 2 * rt.k + 2 ≤ Z) (hlc : ∀ j, j < h → (ℓR j).cost ≤ cl)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ cn) :
    (swSetR rt.k h nbrR ℓR).cost ≤ swSetB h rt.k Z cl cn := by
  have c1 := checkR_cost_le rt nbrR ℓR hnbr ℓ hℓ hh (by omega) hlc hnc
  unfold swSetB
  by_cases hA : rt.Asg ℓ
  · have c2 := permR_cost_le (Z := Z) rt nbrR ℓR hnbr ℓ hℓ hA (by omega) (by omega) hlc hnc
    have c3 := setDR_cost_le (Z := Z) rt.k (rt.perm ℓ hA) (by omega)
    simp only [swSetR, cost_bind]
    rw [checkR_val_lk rt nbrR ℓR hnbr ℓ hℓ hA]
    simp only [cost_bind]
    rw [permR_val rt nbrR ℓR hnbr ℓ hℓ hA]
    omega
  · have hc : (checkR h nbrR ℓR).val = none := by
      rw [checkR_val rt nbrR ℓR hnbr ℓ hℓ]
      have : rt.check ℓ = none := by
        rw [← Option.not_isSome_iff_eq_none, rt.check_isSome_iff]
        exact hA
      rw [this]
      rfl
    have hP : 2 ^ rt.k < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hkP : rt.k * 2 ^ rt.k < 2 ^ Z := by
      have e1 : rt.k * 2 ^ rt.k < 2 ^ rt.k * 2 ^ rt.k :=
        Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      have e2 : 2 ^ rt.k * 2 ^ rt.k ≤ 2 ^ Z := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have c2 := pow2C_cost_le rt.k
    have c2' : rt.k * cB (rt.k + 1) ≤ rt.k * cB Z := Nat.mul_le_mul_left _ (cB_mono (by omega))
    have c3 : cN rt.k (2 ^ rt.k) ≤ cB Z := cN_le_cB (lt_of_lt_of_le Nat.lt_two_pow_self hP.le) hP
    have c4 := replC_cost_le (n := rt.k * 2 ^ rt.k) false hkP
    simp only [swSetR, cost_bind, hc, pow2C_val, mulC_cost, mulC_val]
    omega

/-- The cost bound of the counted link enables of a list. -/
def enSetB (R h Z cl cn : ℕ) : ℕ :=
  120 * (h + 1) ^ 4 * (h + 1 + cB Z + (cl + cn)) + (R * cB Z + h * cB Z +
    R * (3 * (h * (cl + 2 * cB Z + h + 1) + 1) + 4)) + (cB Z + 3 * R * (cB Z + 1))

/-- **The cost of the counted link enables of a list.** -/
theorem enSetR_cost_le (rt : Router R h) (nbrR : ℕ → ℕ → Cnt ℕ) (ℓR : ℕ → Cnt ℕ)
    (hnbr : ∀ (r : Fin R) (l : Fin 3), (nbrR r l).val = Rk.rk (rt.nbr r l))
    (ℓ : Fin h → Fin R) (hℓ : ∀ j : Fin h, (ℓR j).val = ℓ j) (hh : h + 1 < 2 ^ Z)
    (hR : 3 * R + 3 < 2 ^ Z) (hk : rt.k ≤ Z) (hlc : ∀ j, j < h → (ℓR j).cost ≤ cl)
    (hnc : ∀ r l, r < R → l < 3 → (nbrR r l).cost ≤ cn) :
    (enSetR R h nbrR ℓR).cost ≤ enSetB R h Z cl cn := by
  have c1 := checkR_cost_le rt nbrR ℓR hnbr ℓ hℓ hh hk hlc hnc
  unfold enSetB
  have hR' : R < 2 ^ Z := by omega
  by_cases hA : rt.Asg ℓ
  · simp only [enSetR, cost_bind]
    rw [checkR_val_lk rt nbrR ℓR hnbr ℓ hℓ hA]
    simp only [cost_bind, rangeC_val']
    generalize hL : (List.finRange h).map (fun j => (rt.lk ℓ hA j : ℕ)) = lkL
    have hL3 : ∀ j, j < h → lkL.getD j 0 < 3 := by
      intro j hj
      rw [← hL, show j = ((⟨j, hj⟩ : Fin h) : ℕ) from rfl, getD_map_finRange]
      exact (rt.lk ℓ hA _).isLt
    have c2 := rangeC_cost_le' hR'
    have c3 := rangeC_cost_le' (show h < 2 ^ Z by omega)
    have c4 := flatMapC_cost_le (fun r => mapC (fun l => anyC (fun j => do
      let x ← ℓR j
      let c₁ ← eqN x r
      if c₁ then do
        let y ← nthC 0 lkL j
        eqN y l
      else pure false) (List.range h)) [0, 1, 2]) (List.range R)
      (B := 3 * (h * (cl + 2 * cB Z + h + 1) + 1) + 4) fun r hr => by
        rw [List.mem_range] at hr
        have := mapC_cost_le (fun l => anyC (fun j => do
          let x ← ℓR j
          let c₁ ← eqN x r
          if c₁ then do
            let y ← nthC 0 lkL j
            eqN y l
          else pure false) (List.range h)) [0, 1, 2] (B := h * (cl + 2 * cB Z + h + 1))
          fun l hl => by
            have hl3 : l < 3 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega
            refine le_trans (anyC_cost_le _ (List.range h) (B := cl + 2 * cB Z + h) fun j hj => ?_)
              (by simp)
            rw [List.mem_range] at hj
            have hv : (ℓR j).val < R := by
              rw [show j = ((⟨j, hj⟩ : Fin h) : ℕ) from rfl, hℓ]; exact (ℓ _).isLt
            have e1 := hlc j hj
            have e2 : cN (ℓR j).val r ≤ cB Z := cN_le_cB (by omega) (by omega)
            simp only [cost_bind, eqN_cost, eqN_val]
            split_ifs
            · simp only [cost_bind, eqN_cost, nthC_val]
              have e3 := nthC_cost_le 0 lkL j
              have e4 : cN (lkL.getD j 0) l ≤ cB Z := cN_le_cB
                (by have := hL3 j hj; omega) (by omega)
              omega
            · simp only [cost_pure]; omega
        simp only [List.length_cons, List.length_nil] at this
        simp only [mapC_val, List.length_map, List.length_cons, List.length_nil]
        omega
    rw [List.length_range] at c4
    omega
  · have hc : (checkR h nbrR ℓR).val = none := by
      rw [checkR_val rt nbrR ℓR hnbr ℓ hℓ]
      have : rt.check ℓ = none := by
        rw [← Option.not_isSome_iff_eq_none, rt.check_isSome_iff]
        exact hA
      rw [this]
      rfl
    have c2 : cN 3 R ≤ cB Z := cN_le_cB (by omega) hR'
    have c3 := replC_cost_le (n := 3 * R) false (show 3 * R < 2 ^ Z by omega)
    simp only [enSetR, cost_bind, hc, mulC_cost, mulC_val]
    omega

end SetCost

end Settings

end Bank

end Gen

end Graded
