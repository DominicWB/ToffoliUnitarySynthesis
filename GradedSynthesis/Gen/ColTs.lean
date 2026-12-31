import GradedSynthesis.Gen.ColNode
import GradedSynthesis.Colour.TsCirc

/-!
# Counted generation of the controlled timestamp transposition (Section 4.4)

Generators on wire numbers (`Gen/Reg.lean`) for the classical gate list `TsCirc.tsC = M ++ F ++ M`
of `Colour/TsCirc.lean`:

* the colour block: `mBitR`, `mMidR`, `mBlkR` (`TsCirc.mBit`, `mMid`, `mBlk`), the colours
  `t₀, t₁ : Fin n → Bool` read through counted bit families `t0R`, `t1R`;
* the condition `c ← c ⊕ P(a, e)`: `pGatesR` (`TsCirc.pGates`), the condition `P` read through a
  counted family `PR` on the ranks of `Bool` (`false ↦ 0`, `true ↦ 1`);
* the NOR-ladder `norChainR` (`TsCirc.norChain`) and the flip block `fBlkR` (`TsCirc.fBlk`);
* the wire lists `ysLR`, `wkLR`, `accLR` (`TsCirc.ysL`, `wkL` along `Rk.elems`, `accL`) and the
  blocks of the circuit `mTR`, `fTR` and **`tsCR`** (`TsCirc.mT`, `fT`, `tsC`).

The timestamp register is a counted family `tsR` on `0, …, n`, the work register a family `wkR`
on the ranks of the work type (`nw = |Wt|` of them), the ancillas a family `ancR` on
`0, …, n + nw + 1`. Every value lemma states that the generated list is the abstract list
relabelled by any numbering `f` computed by the families; the cost of `tsCR` is at most
`(n + nw + 1) (9 cB Z + 3 c_ts + c_wk + 6 c_anc + 4 c_t + 4 c_P + 80)` (`tsCR_cost_le`).
-/

namespace Graded

namespace Gen

open Exec

namespace TsCirc

variable {ι : Type*}

/-! ### The colour block -/

section MBlk

/-- **Counted bit `i` of the CNOT layer** (`TsCirc.mBit b q y t₀ t₁ i`). -/
def mBitR (b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (i : ℕ) : Cnt (List (Gate ℕ)) := do
  let yi ← yR i
  let a ← t0R i
  let c ← t1R i
  let d ← bxorC a c
  pure ((if a then [Gate.cnot b yi] else []) ++ (if d then [Gate.cnot q yi] else []))

theorem mBitR_val {n : ℕ} (f : ι → ℕ) (b q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool)
    (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (hy : ∀ i : Fin n, (yR i).val = f (y i))
    (ht0 : ∀ i : Fin n, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin n, (t1R i).val = t₁ i)
    (i : Fin n) :
    (mBitR (f b) (f q) yR t0R t1R i).val = (Graded.TsCirc.mBit b q y t₀ t₁ i).map (Gate.map f) := by
  simp only [mBitR, val_bind, val_pure, bxorC_val, hy i, ht0 i, ht1 i, Graded.TsCirc.mBit,
    List.map_append]
  split_ifs <;> rfl

lemma mBitR_cost (b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (i : ℕ) :
    (mBitR b q yR t0R t1R i).cost = (yR i).cost + (t0R i).cost + (t1R i).cost + 1 := by
  simp only [mBitR, cost_bind, bxorC_cost, cost_pure]
  ring

lemma length_mBitR_le (b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (i : ℕ) :
    (mBitR b q yR t0R t1R i).val.length ≤ 2 := by
  simp only [mBitR, val_bind, val_pure, List.length_append]
  split_ifs <;> simp

/-- **The counted CNOT layer of the colour block** (`TsCirc.mMid`): the bits `0, …, n − 1`. -/
def mMidR (n b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) :=
  forFlatC n (mBitR b q yR t0R t1R)

theorem mMidR_val {n : ℕ} (f : ι → ℕ) (b q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool)
    (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (hy : ∀ i : Fin n, (yR i).val = f (y i))
    (ht0 : ∀ i : Fin n, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin n, (t1R i).val = t₁ i) :
    (mMidR n (f b) (f q) yR t0R t1R).val = (Graded.TsCirc.mMid b q y t₀ t₁).map (Gate.map f) := by
  rw [mMidR, forFlatC_val, Graded.TsCirc.mMid, List.map_flatMap]
  exact List.flatMap_congr fun i _ => mBitR_val f b q y t₀ t₁ yR t0R t1R hy ht0 ht1 i

lemma length_mMidR_le (n b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) :
    (mMidR n b q yR t0R t1R).val.length ≤ 2 * n := by
  rw [mMidR, forFlatC_val, List.length_flatMap]
  have := List.sum_le_card_nsmul ((List.finRange n).map fun i : Fin n =>
    (mBitR b q yR t0R t1R i).val.length) 2 (fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact length_mBitR_le _ _ _ _ _ _)
  simp only [List.length_map, List.length_finRange, smul_eq_mul] at this
  omega

/-- The cost of the CNOT layer: with the families costing at most `cy` and `ct` on `0, …, n − 1`
and `n < 2^Z`. -/
lemma mMidR_cost_le {Z : ℕ} (n b q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (cy ct : ℕ)
    (hn : n < 2 ^ Z) (hy : ∀ i, i < n → (yR i).cost ≤ cy)
    (ht0 : ∀ i, i < n → (t0R i).cost ≤ ct) (ht1 : ∀ i, i < n → (t1R i).cost ≤ ct) :
    (mMidR n b q yR t0R t1R).cost ≤ n * (cB Z + cy + 2 * ct + 4) := by
  rw [mMidR]
  have h := forFlatC_cost_le (B := cy + 2 * ct + 4) n (mBitR b q yR t0R t1R) hn fun i hi => by
    rw [mBitR_cost]
    have := length_mBitR_le b q yR t0R t1R i
    have := hy i hi
    have := ht0 i hi
    have := ht1 i hi
    omega
  calc _ ≤ n * (cB Z + (cy + 2 * ct + 4)) := h
    _ = n * (cB Z + cy + 2 * ct + 4) := by ring

/-- **The counted colour block** (`TsCirc.mBlk b a q y t₀ t₁`). -/
def mBlkR (n b a q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let m ← mMidR n b q yR t0R t1R
  let l ← appendC [Gate.toffoli b a q] m
  appendC l [Gate.toffoli b a q]

theorem mBlkR_val {n : ℕ} (f : ι → ℕ) (b a q : ι) (y : Fin n → ι) (t₀ t₁ : Fin n → Bool)
    (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (hy : ∀ i : Fin n, (yR i).val = f (y i))
    (ht0 : ∀ i : Fin n, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin n, (t1R i).val = t₁ i) :
    (mBlkR n (f b) (f a) (f q) yR t0R t1R).val =
      (Graded.TsCirc.mBlk b a q y t₀ t₁).map (Gate.map f) := by
  simp only [mBlkR, val_bind, appendC_val, mMidR_val f b q y t₀ t₁ yR t0R t1R hy ht0 ht1,
    Graded.TsCirc.mBlk, List.reverse_singleton, List.map_append, List.map_cons, List.map_nil,
    Gate.map]

lemma length_mBlkR_le (n b a q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) :
    (mBlkR n b a q yR t0R t1R).val.length ≤ 2 * n + 2 := by
  simp only [mBlkR, val_bind, appendC_val, List.length_append, List.length_cons, List.length_nil]
  have := length_mMidR_le n b q yR t0R t1R
  omega

lemma mBlkR_cost_le {Z : ℕ} (n b a q : ℕ) (yR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) (cy ct : ℕ)
    (hn : n < 2 ^ Z) (hy : ∀ i, i < n → (yR i).cost ≤ cy)
    (ht0 : ∀ i, i < n → (t0R i).cost ≤ ct) (ht1 : ∀ i, i < n → (t1R i).cost ≤ ct) :
    (mBlkR n b a q yR t0R t1R).cost ≤ n * (cB Z + cy + 2 * ct + 6) + 4 := by
  simp only [mBlkR, cost_bind, appendC_cost, appendC_val, List.length_append, List.length_cons,
    List.length_nil]
  have h1 := mMidR_cost_le n b q yR t0R t1R cy ct hn hy ht0 ht1
  have h2 := length_mMidR_le n b q yR t0R t1R
  nlinarith

end MBlk

/-! ### The condition and the NOR-ladder -/

section PGates

/-- **The counted condition gates** `c ← c ⊕ P(a, e)` (`TsCirc.pGates`), through the algebraic
normal form of `P`; `PR` gives `P` on the ranks of `Bool` (`false ↦ 0`, `true ↦ 1`). -/
def pGatesR (PR : ℕ → ℕ → Cnt Bool) (wa we c : ℕ) : Cnt (List (Gate ℕ)) := do
  let p00 ← PR 0 0
  let p10 ← PR 1 0
  let p01 ← PR 0 1
  let p11 ← PR 1 1
  let x1 ← bxorC p00 p10
  let x2 ← bxorC p00 p01
  let x3 ← bxorC p01 p11
  let x4 ← bxorC x1 x3
  litC ((if p00 then [Gate.x c] else []) ++ (if x1 then [Gate.cnot wa c] else []) ++
    (if x2 then [Gate.cnot we c] else []) ++ (if x4 then [Gate.toffoli wa we c] else []))

theorem pGatesR_val (f : ι → ℕ) (P : Bool → Bool → Bool) (PR : ℕ → ℕ → Cnt Bool)
    (hP : ∀ a e : Bool, (PR (Rk.rk a) (Rk.rk e)).val = P a e) (wa we c : ι) :
    (pGatesR PR (f wa) (f we) (f c)).val = (Graded.TsCirc.pGates P wa we c).map (Gate.map f) := by
  have h00 : (PR 0 0).val = P false false := hP false false
  have h10 : (PR 1 0).val = P true false := hP true false
  have h01 : (PR 0 1).val = P false true := hP false true
  have h11 : (PR 1 1).val = P true true := hP true true
  simp only [pGatesR, val_bind, bxorC_val, litC_val, h00, h10, h01, h11, Graded.TsCirc.pGates,
    List.map_append]
  split_ifs <;> rfl

lemma length_pGatesR_le (PR : ℕ → ℕ → Cnt Bool) (wa we c : ℕ) :
    (pGatesR PR wa we c).val.length ≤ 4 := by
  simp only [pGatesR, val_bind, bxorC_val, litC_val, List.length_append]
  split_ifs <;> simp

/-- The cost of the condition gates: four reads of `P` costing at most `cP`, four exclusive ors
and at most four cells. -/
lemma pGatesR_cost_le (PR : ℕ → ℕ → Cnt Bool) (wa we c cP : ℕ)
    (hP : ∀ a e, a ≤ 1 → e ≤ 1 → (PR a e).cost ≤ cP) :
    (pGatesR PR wa we c).cost ≤ 4 * cP + 8 := by
  have h1 := hP 0 0 (by norm_num) (by norm_num)
  have h2 := hP 1 0 (by norm_num) (by norm_num)
  have h3 := hP 0 1 (by norm_num) (by norm_num)
  have h4 := hP 1 1 (by norm_num) (by norm_num)
  have hl := length_pGatesR_le PR wa we c
  simp only [pGatesR, val_bind, bxorC_val, litC_val] at hl
  simp only [pGatesR, cost_bind, bxorC_cost, litC_cost, bxorC_val]
  omega

end PGates

section NorChain

/-- **The counted NOR-ladder** (`TsCirc.norChain`): one operation per step. -/
def norChainR : ℕ → List ℕ → List ℕ → Cnt (List (Gate ℕ))
  | p, x :: xs, a :: as => do
    let rest ← norChainR a xs as
    tick 1
    pure (Gate.toffoli p x a :: Gate.cnot p a :: rest)
  | _, _, _ => pure []

theorem norChainR_val (f : ι → ℕ) :
    ∀ (p : ι) (xs as : List ι),
      (norChainR (f p) (xs.map f) (as.map f)).val =
        (Graded.TsCirc.norChain p xs as).map (Gate.map f)
  | p, x :: xs, a :: as => by
    simp only [List.map_cons, norChainR, val_bind, val_pure, Graded.TsCirc.norChain,
      norChainR_val f a xs as]
    rfl
  | _, [], _ => by simp [norChainR, Graded.TsCirc.norChain]
  | _, _ :: _, [] => by simp [norChainR, Graded.TsCirc.norChain]

theorem norChainR_cost_le : ∀ (p : ℕ) (xs as : List ℕ), (norChainR p xs as).cost ≤ xs.length
  | p, x :: xs, a :: as => by
    simp only [norChainR, cost_bind, cost_tick, cost_pure, List.length_cons]
    have := norChainR_cost_le a xs as
    omega
  | _, [], _ => by simp [norChainR]
  | _, _ :: _, [] => by simp [norChainR]

lemma length_norChainR_le : ∀ (p : ℕ) (xs as : List ℕ),
    (norChainR p xs as).val.length ≤ 2 * xs.length
  | p, x :: xs, a :: as => by
    simp only [norChainR, val_bind, val_pure, List.length_cons]
    have := length_norChainR_le a xs as
    omega
  | _, [], _ => by simp [norChainR]
  | _, _ :: _, [] => by simp [norChainR]

end NorChain

/-! ### The flip block -/

section FBlk

/-- **The counted flip block** (`TsCirc.fBlk P b wa we p u₁ u₂ as ys ws`): the condition, the
NOR-ladder over `ys ++ ws`, the two CNOTs into `b`, and the reversed computation. -/
def fBlkR (PR : ℕ → ℕ → Cnt Bool) (b wa we p u₁ u₂ : ℕ) (as ys ws : List ℕ) :
    Cnt (List (Gate ℕ)) := do
  let pg ← pGatesR PR wa we p
  let yw ← appendC ys ws
  let nc ← norChainR p yw as
  let c ← appendC pg nc
  let r ← reverseC c
  let l ← appendC c [Gate.cnot u₁ b, Gate.cnot u₂ b]
  appendC l r

theorem fBlkR_val (f : ι → ℕ) (P : Bool → Bool → Bool) (PR : ℕ → ℕ → Cnt Bool)
    (hP : ∀ a e : Bool, (PR (Rk.rk a) (Rk.rk e)).val = P a e) (b wa we p u₁ u₂ : ι)
    (as ys ws : List ι) :
    (fBlkR PR (f b) (f wa) (f we) (f p) (f u₁) (f u₂) (as.map f) (ys.map f) (ws.map f)).val =
      (Graded.TsCirc.fBlk P b wa we p u₁ u₂ as ys ws).map (Gate.map f) := by
  have e : ys.map f ++ ws.map f = (ys ++ ws).map f := (List.map_append).symm
  simp only [fBlkR, val_bind, appendC_val, reverseC_val, pGatesR_val f P PR hP]
  rw [e, norChainR_val f]
  simp only [Graded.TsCirc.fBlk, List.map_append, List.map_reverse, List.map_cons, List.map_nil,
    Gate.map]

lemma length_fBlkR_le (PR : ℕ → ℕ → Cnt Bool) (b wa we p u₁ u₂ : ℕ) (as ys ws : List ℕ) :
    (fBlkR PR b wa we p u₁ u₂ as ys ws).val.length ≤ 4 * (ys.length + ws.length) + 10 := by
  simp only [fBlkR, val_bind, appendC_val, reverseC_val, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil]
  have := length_pGatesR_le PR wa we p
  have := length_norChainR_le p (ys ++ ws) as
  rw [List.length_append] at this
  omega

/-- The cost of the flip block: four reads of `P` costing at most `cP`, and `O(|ys| + |ws|)`. -/
lemma fBlkR_cost_le (PR : ℕ → ℕ → Cnt Bool) (b wa we p u₁ u₂ cP : ℕ) (as ys ws : List ℕ)
    (hP : ∀ a e, a ≤ 1 → e ≤ 1 → (PR a e).cost ≤ cP) :
    (fBlkR PR b wa we p u₁ u₂ as ys ws).cost ≤ 4 * cP + 10 * (ys.length + ws.length) + 30 := by
  simp only [fBlkR, cost_bind, appendC_cost, reverseC_cost, appendC_val, List.length_append,
    List.length_cons, List.length_nil]
  have h1 := pGatesR_cost_le PR wa we p cP hP
  have h2 := length_pGatesR_le PR wa we p
  have h3 := norChainR_cost_le p (ys ++ ws) as
  have h4 := length_norChainR_le p (ys ++ ws) as
  rw [List.length_append] at h3 h4
  omega

end FBlk

/-! ### The wire lists and the circuit -/

section Main

/-- **The counted `y` wires of the timestamp** (`TsCirc.ysL`): the timestamp wires `1, …, n`. -/
def ysLR (n : ℕ) (tsR : ℕ → Cnt ℕ) : Cnt (List ℕ) :=
  forC n fun i => do
    let j ← addN i 1
    tsR j

theorem ysLR_val {n : ℕ} (f : ι → ℕ) (ts : Fin (n + 1) → ι) (tsR : ℕ → Cnt ℕ)
    (hts : ∀ i : Fin (n + 1), (tsR i).val = f (ts i)) :
    (ysLR n tsR).val = (Graded.TsCirc.ysL ts).map f := by
  rw [ysLR, forC_val, Graded.TsCirc.ysL, List.ofFn_eq_map, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [val_bind, addN_val, Function.comp_apply]
  exact hts i.succ

lemma length_ysLR (n : ℕ) (tsR : ℕ → Cnt ℕ) : (ysLR n tsR).val.length = n :=
  length_forC_val _ _

lemma ysLR_cost_le {Z : ℕ} (n : ℕ) (tsR : ℕ → Cnt ℕ) (cts : ℕ) (hn : n + 1 < 2 ^ Z)
    (hts : ∀ i, i < n + 1 → (tsR i).cost ≤ cts) :
    (ysLR n tsR).cost ≤ n * (2 * cB Z + cts + 1) := by
  have := forC_cost_le (Z := Z) (B := cB Z + cts) n (fun i => do
    let j ← addN i 1
    tsR j) (by omega) fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have h1 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have h2 := hts (i + 1) (by omega)
      omega
  rw [ysLR]
  calc _ ≤ n * (cB Z + (cB Z + cts) + 1) := this
    _ = n * (2 * cB Z + cts + 1) := by ring

/-- **The counted work wires** (`TsCirc.wkL`): the work family `wkR` on the ranks
`0, …, nw − 1`, in the order of `Rk.elems`. -/
def wkLR (nw : ℕ) (wkR : ℕ → Cnt ℕ) : Cnt (List ℕ) := forC nw wkR

theorem wkLR_val {Wt : Type*} [Rk Wt] (f : ι → ℕ) (wk : Wt → ι) (wkR : ℕ → Cnt ℕ)
    (hwk : ∀ w : Wt, (wkR (Rk.rk w)).val = f (wk w)) {nw : ℕ} (hnw : nw = Rk.card Wt) :
    (wkLR nw wkR).val = (Graded.TsCirc.wkL wk).map f := by
  subst hnw
  rw [wkLR, forC_val, Graded.TsCirc.wkL, List.map_map]
  rw [show (List.finRange (Rk.card Wt)).map (fun i : Fin (Rk.card Wt) => (wkR i).val) =
      (List.range (Rk.card Wt)).map (fun r => (wkR r).val) by
    rw [← List.map_coe_finRange_eq_range, List.map_map]; rfl]
  rw [← Rk.map_rk_elems, List.map_map]
  refine List.map_congr_left fun w _ => ?_
  exact hwk w

lemma length_wkLR (nw : ℕ) (wkR : ℕ → Cnt ℕ) : (wkLR nw wkR).val.length = nw :=
  length_forC_val _ _

lemma wkLR_cost_le {Z : ℕ} (nw : ℕ) (wkR : ℕ → Cnt ℕ) (cwk : ℕ) (hnw : nw < 2 ^ Z)
    (hwk : ∀ i, i < nw → (wkR i).cost ≤ cwk) : (wkLR nw wkR).cost ≤ nw * (cB Z + cwk + 1) :=
  forC_cost_le nw wkR hnw hwk

/-- **The counted ladder wires** (`TsCirc.accL`): the ancillas `2, …, n + nw + 1`. -/
def accLR (n nw : ℕ) (ancR : ℕ → Cnt ℕ) : Cnt (List ℕ) := do
  let m ← addN n nw
  forC m fun k => do
    let j ← addN k 2
    ancR j

theorem accLR_val {n : ℕ} {Wt : Type*} [Fintype Wt] (f : ι → ℕ)
    (anc : Fin (n + Fintype.card Wt + 2) → ι) (ancR : ℕ → Cnt ℕ)
    (hanc : ∀ k : Fin (n + Fintype.card Wt + 2), (ancR k).val = f (anc k)) {nw : ℕ}
    (hnw : nw = Fintype.card Wt) :
    (accLR n nw ancR).val = (Graded.TsCirc.accL (Wt := Wt) anc).map f := by
  subst hnw
  simp only [accLR, val_bind, addN_val]
  rw [forC_val, Graded.TsCirc.accL, List.ofFn_eq_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [val_bind, addN_val, Function.comp_apply]
  exact hanc k.succ.succ

lemma length_accLR (n nw : ℕ) (ancR : ℕ → Cnt ℕ) : (accLR n nw ancR).val.length = n + nw := by
  simp only [accLR, val_bind, addN_val, length_forC_val]

lemma accLR_cost_le {Z : ℕ} (n nw : ℕ) (ancR : ℕ → Cnt ℕ) (ca : ℕ) (hZ : n + nw + 2 < 2 ^ Z)
    (hanc : ∀ k, k < n + nw + 2 → (ancR k).cost ≤ ca) :
    (accLR n nw ancR).cost ≤ (n + nw + 1) * (2 * cB Z + ca + 1) := by
  simp only [accLR, cost_bind, addN_cost, addN_val]
  have h0 : cN n nw ≤ cB Z := cN_le_cB (by omega) (by omega)
  have := forC_cost_le (Z := Z) (B := cB Z + ca) (n + nw) (fun k => do
    let j ← addN k 2
    ancR j) (by omega) fun k hk => by
      simp only [cost_bind, addN_cost, addN_val]
      have h1 : cN k 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have h2 := hanc (k + 2) (by omega)
      omega
  nlinarith

/-- **The counted colour block of `tsC`** (`TsCirc.mT`): ancilla `0` holds `b ∧ a`. -/
def mTR (n : ℕ) (tsR : ℕ → Cnt ℕ) (wa : ℕ) (ancR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool) :
    Cnt (List (Gate ℕ)) := do
  let b ← tsR 0
  let q ← ancR 0
  mBlkR n b wa q (fun i => do let j ← addN i 1; tsR j) t0R t1R

theorem mTR_val {n : ℕ} {Wt : Type*} [Fintype Wt] (f : ι → ℕ) (ts : Fin (n + 1) → ι) (wa : ι)
    (anc : Fin (n + Fintype.card Wt + 2) → ι) (t₀ t₁ : Fin n → Bool) (tsR ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (hts : ∀ i : Fin (n + 1), (tsR i).val = f (ts i))
    (hanc : ∀ k : Fin (n + Fintype.card Wt + 2), (ancR k).val = f (anc k))
    (ht0 : ∀ i : Fin n, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin n, (t1R i).val = t₁ i) :
    (mTR n tsR (f wa) ancR t0R t1R).val =
      (Graded.TsCirc.mT (Wt := Wt) ts wa anc t₀ t₁).map (Gate.map f) := by
  have h0 : (tsR 0).val = f (ts 0) := hts 0
  have h1 : (ancR 0).val = f (anc 0) := hanc 0
  simp only [mTR, val_bind, h0, h1]
  exact mBlkR_val f (ts 0) wa (anc 0) (fun i => ts i.succ) t₀ t₁ _ t0R t1R
    (fun i => by simp only [val_bind, addN_val]; exact hts i.succ) ht0 ht1

lemma length_mTR_le (n : ℕ) (tsR : ℕ → Cnt ℕ) (wa : ℕ) (ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) : (mTR n tsR wa ancR t0R t1R).val.length ≤ 2 * n + 2 := by
  simp only [mTR, val_bind]
  exact length_mBlkR_le _ _ _ _ _ _ _

lemma mTR_cost_le {Z : ℕ} (n : ℕ) (tsR : ℕ → Cnt ℕ) (wa : ℕ) (ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (cts ca ct : ℕ) (hn : n + 1 < 2 ^ Z)
    (hts : ∀ i, i < n + 1 → (tsR i).cost ≤ cts) (hanc0 : (ancR 0).cost ≤ ca)
    (ht0 : ∀ i, i < n → (t0R i).cost ≤ ct) (ht1 : ∀ i, i < n → (t1R i).cost ≤ ct) :
    (mTR n tsR wa ancR t0R t1R).cost ≤ (n + 1) * (2 * cB Z + cts + ca + 2 * ct + 6) := by
  simp only [mTR, cost_bind]
  have h0 := hts 0 (by omega)
  have h1 := mBlkR_cost_le (Z := Z) n (tsR 0).val wa (ancR 0).val
    (fun i => do let j ← addN i 1; tsR j) t0R t1R (cB Z + cts) ct (by omega)
    (fun i hi => by
      simp only [cost_bind, addN_cost, addN_val]
      have c1 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c2 := hts (i + 1) (by omega)
      omega) ht0 ht1
  nlinarith

/-- **The counted flip block of `tsC`** (`TsCirc.fT`): ancilla `1` holds `P(a, e)`, the ladder
wires after `y` and after `(y, work)` are the ancillas `n + 1` and `n + nw + 1`. -/
def fTR (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (PR : ℕ → ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let b ← tsR 0
  let p ← ancR 1
  let i₁ ← addN n 1
  let u₁ ← ancR i₁
  let s ← addN n nw
  let i₂ ← addN s 1
  let u₂ ← ancR i₂
  let as ← accLR n nw ancR
  let ys ← ysLR n tsR
  let ws ← wkLR nw wkR
  fBlkR PR b wa we p u₁ u₂ as ys ws

theorem fTR_val {n : ℕ} {Wt : Type*} [Fintype Wt] [Rk Wt] (f : ι → ℕ) (ts : Fin (n + 1) → ι)
    (wk : Wt → ι) (wa we : ι) (anc : Fin (n + Fintype.card Wt + 2) → ι) (P : Bool → Bool → Bool)
    (tsR wkR ancR : ℕ → Cnt ℕ) (PR : ℕ → ℕ → Cnt Bool)
    (hts : ∀ i : Fin (n + 1), (tsR i).val = f (ts i))
    (hwk : ∀ w : Wt, (wkR (Rk.rk w)).val = f (wk w))
    (hanc : ∀ k : Fin (n + Fintype.card Wt + 2), (ancR k).val = f (anc k))
    (hP : ∀ a e : Bool, (PR (Rk.rk a) (Rk.rk e)).val = P a e) {nw : ℕ}
    (hnw : nw = Fintype.card Wt) :
    (fTR n nw tsR wkR (f wa) (f we) ancR PR).val =
      (Graded.TsCirc.fT ts wk wa we anc P).map (Gate.map f) := by
  subst hnw
  have hb : (tsR 0).val = f (ts 0) := hts 0
  have hp : (ancR 1).val = f (anc (Fin.succ 0)) := hanc (Fin.succ 0)
  have hu₁ : (ancR (n + 1)).val = f (anc ⟨n + 1, by omega⟩) := hanc ⟨n + 1, by omega⟩
  have hu₂ : (ancR (n + Fintype.card Wt + 1)).val =
      f (anc ⟨n + Fintype.card Wt + 1, by omega⟩) := hanc ⟨n + Fintype.card Wt + 1, by omega⟩
  simp only [fTR, val_bind, addN_val, hb, hp, hu₁, hu₂,
    accLR_val f anc ancR hanc rfl, ysLR_val f ts tsR hts,
    wkLR_val f wk wkR hwk (Rk.card_eq_fintypeCard).symm]
  exact fBlkR_val f P PR hP _ _ _ _ _ _ _ _ _

lemma length_fTR_le (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (PR : ℕ → ℕ → Cnt Bool) : (fTR n nw tsR wkR wa we ancR PR).val.length ≤
      4 * (n + nw) + 10 := by
  simp only [fTR, val_bind, addN_val]
  have := length_fBlkR_le PR (tsR 0).val wa we (ancR 1).val (ancR (n + 1)).val
    (ancR (n + nw + 1)).val (accLR n nw ancR).val (ysLR n tsR).val (wkLR nw wkR).val
  rwa [length_ysLR, length_wkLR] at this

lemma fTR_cost_le {Z : ℕ} (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (PR : ℕ → ℕ → Cnt Bool) (cts cwk ca cP : ℕ) (hZ : n + nw + 2 < 2 ^ Z)
    (hts : ∀ i, i < n + 1 → (tsR i).cost ≤ cts) (hwk : ∀ i, i < nw → (wkR i).cost ≤ cwk)
    (hanc : ∀ k, k < n + nw + 2 → (ancR k).cost ≤ ca)
    (hP : ∀ a e, a ≤ 1 → e ≤ 1 → (PR a e).cost ≤ cP) :
    (fTR n nw tsR wkR wa we ancR PR).cost ≤
      (n + nw + 1) * (5 * cB Z + cts + cwk + 4 * ca + 4 * cP + 50) := by
  simp only [fTR, cost_bind, addN_cost, addN_val]
  have c1 : cN n 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN n nw ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (n + nw) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have a0 := hts 0 (by omega)
  have a1 := hanc 1 (by omega)
  have a2 := hanc (n + 1) (by omega)
  have a3 := hanc (n + nw + 1) (by omega)
  have h1 := accLR_cost_le n nw ancR ca hZ hanc
  have h2 := ysLR_cost_le (Z := Z) n tsR cts (by omega) hts
  have h3 := wkLR_cost_le (Z := Z) nw wkR cwk (by omega) hwk
  have h4 := fBlkR_cost_le PR (tsR 0).val wa we (ancR 1).val (ancR (n + 1)).val
    (ancR (n + nw + 1)).val cP (accLR n nw ancR).val (ysLR n tsR).val (wkLR nw wkR).val hP
  rw [length_ysLR, length_wkLR] at h4
  nlinarith

/-- **The counted controlled timestamp transposition** (`TsCirc.tsC`): `M ++ F ++ M`. -/
def tsCR (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (PR : ℕ → ℕ → Cnt Bool) : Cnt (List (Gate ℕ)) := do
  let m ← mTR n tsR wa ancR t0R t1R
  let fl ← fTR n nw tsR wkR wa we ancR PR
  let l ← appendC m fl
  appendC l m

/-- **The controlled timestamp transposition, relabelled by `f`.** -/
theorem tsCR_val {n : ℕ} {Wt : Type*} [Fintype Wt] [Rk Wt] (f : ι → ℕ) (ts : Fin (n + 1) → ι)
    (wk : Wt → ι) (wa we : ι) (anc : Fin (n + Fintype.card Wt + 2) → ι) (t₀ t₁ : Fin n → Bool)
    (P : Bool → Bool → Bool) (tsR wkR ancR : ℕ → Cnt ℕ) (t0R t1R : ℕ → Cnt Bool)
    (PR : ℕ → ℕ → Cnt Bool) (hts : ∀ i : Fin (n + 1), (tsR i).val = f (ts i))
    (hwk : ∀ w : Wt, (wkR (Rk.rk w)).val = f (wk w))
    (hanc : ∀ k : Fin (n + Fintype.card Wt + 2), (ancR k).val = f (anc k))
    (ht0 : ∀ i : Fin n, (t0R i).val = t₀ i) (ht1 : ∀ i : Fin n, (t1R i).val = t₁ i)
    (hP : ∀ a e : Bool, (PR (Rk.rk a) (Rk.rk e)).val = P a e) {nw : ℕ}
    (hnw : nw = Fintype.card Wt) :
    (tsCR n nw tsR wkR (f wa) (f we) ancR t0R t1R PR).val =
      (Graded.TsCirc.tsC ts wk wa we anc t₀ t₁ P).map (Gate.map f) := by
  simp only [tsCR, val_bind, appendC_val,
    mTR_val f ts wa anc t₀ t₁ tsR ancR t0R t1R hts hanc ht0 ht1,
    fTR_val f ts wk wa we anc P tsR wkR ancR PR hts hwk hanc hP hnw, Graded.TsCirc.tsC,
    List.map_append]

lemma length_tsCR_le (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (PR : ℕ → ℕ → Cnt Bool) :
    (tsCR n nw tsR wkR wa we ancR t0R t1R PR).val.length ≤ 8 * (n + nw) + 14 := by
  simp only [tsCR, val_bind, appendC_val, List.length_append]
  have := length_mTR_le n tsR wa ancR t0R t1R
  have := length_fTR_le n nw tsR wkR wa we ancR PR
  omega

/-- **The cost of the controlled timestamp transposition**: with the timestamp family costing at
most `cts` on `0, …, n`, the work family `cwk` on `0, …, nw − 1`, the ancilla family `ca` on
`0, …, n + nw + 1`, the colour families `ct` on `0, …, n − 1`, the condition `cP`, and
`n + nw + 2 < 2^Z`. -/
theorem tsCR_cost_le {Z : ℕ} (n nw : ℕ) (tsR wkR : ℕ → Cnt ℕ) (wa we : ℕ) (ancR : ℕ → Cnt ℕ)
    (t0R t1R : ℕ → Cnt Bool) (PR : ℕ → ℕ → Cnt Bool) (cts cwk ca ct cP : ℕ)
    (hZ : n + nw + 2 < 2 ^ Z) (hts : ∀ i, i < n + 1 → (tsR i).cost ≤ cts)
    (hwk : ∀ i, i < nw → (wkR i).cost ≤ cwk) (hanc : ∀ k, k < n + nw + 2 → (ancR k).cost ≤ ca)
    (ht0 : ∀ i, i < n → (t0R i).cost ≤ ct) (ht1 : ∀ i, i < n → (t1R i).cost ≤ ct)
    (hP : ∀ a e, a ≤ 1 → e ≤ 1 → (PR a e).cost ≤ cP) :
    (tsCR n nw tsR wkR wa we ancR t0R t1R PR).cost ≤
      (n + nw + 1) * (9 * cB Z + 3 * cts + cwk + 6 * ca + 4 * ct + 4 * cP + 80) := by
  simp only [tsCR, cost_bind, appendC_cost, appendC_val, List.length_append]
  have h1 := mTR_cost_le (Z := Z) n tsR wa ancR t0R t1R cts ca ct (by omega) hts
    (hanc 0 (by omega)) ht0 ht1
  have h2 := fTR_cost_le n nw tsR wkR wa we ancR PR cts cwk ca cP hZ hts hwk hanc hP
  have h3 := length_mTR_le n tsR wa ancR t0R t1R
  have h4 := length_fTR_le n nw tsR wkR wa we ancR PR
  nlinarith

end Main

end TsCirc

end Gen

end Graded
