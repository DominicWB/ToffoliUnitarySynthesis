import GradedSynthesis.Gen.PlanSphere

/-!
# Counted deletion scan of the points of the deterministic bank (Lemma 6.2)

The points of the deterministic bank of Lemma 6.2 are the sphere points left by the deletion
scan `Bank.greedy`, which repeatedly deletes the first point `u` minimising the number of bad
ordered pairs `#odBad (V.erase u)` (`Bank.scanMin`). Here the scan is a counted computation
(Theorem 2.2):

* `card_odBad_eq`: for a duplicate-free list `L`, `#odBad L.toFinset` is the number of ordered
  pairs `(x, y)` of `L ×ˢ L` with `x ≠ y` and `T < |x · y|`; `odBadC` counts them;
* `scanMinC`, `greedyC`, `ptsLC`: the counted scan, deletion and points (`scanMinC_val`,
  `greedyC_val`, `ptsLC_val`), with costs at most `w` times `greedyCnt` and `ptsOps` of
  `BankD/Ops.lean` (`greedyC_cost_le`, `ptsLC_cost_le`);
* `ballConfC`: the counted conflict `sqn (x − y) ≤ 4T` of the colouring of the points, at most
  `2 vOp d` operations (`ballConfC_cost_le`).
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Algo Graded.Bank

/-! ### Counting the bad pairs on a list -/

lemma toFinset_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) (u : α) :
    l.toFinset.erase u = (l.erase u).toFinset := by
  ext a
  rw [Finset.mem_erase, List.mem_toFinset, List.mem_toFinset, hl.mem_erase_iff]

lemma toFinset_product {α β : Type} [DecidableEq α] [DecidableEq β] (l₁ : List α)
    (l₂ : List β) : (l₁ ×ˢ l₂).toFinset = l₁.toFinset ×ˢ l₂.toFinset := by
  ext ⟨a, b⟩
  simp [List.mem_product, Finset.mem_product]

/-- **The bad pairs of a duplicate-free list, counted on the list.** -/
lemma card_odBad_eq {α : Type} [DecidableEq α] (bad : α → α → Prop) [DecidableRel bad]
    {L : List α} (hL : L.Nodup) :
    (odBad bad L.toFinset).card =
      ((L ×ˢ L).filter fun p => decide (p.1 ≠ p.2 ∧ bad p.1 p.2)).length := by
  rw [← List.toFinset_card_of_nodup ((hL.product hL).filter _), List.toFinset_filter,
    toFinset_product]
  unfold odBad
  congr 1
  exact Finset.filter_congr fun p _ => by simp

variable {d : ℕ}

/-- **The counted test of a bad ordered pair**: distinct points with `T < |x · y|`. -/
def badPairC (T : ℤ) (p : (Fin d → ℤ) × (Fin d → ℤ)) : Cnt Bool := do
  let e ← veqC p.1 p.2
  if e then pure false else do
    let t ← dotC p.1 p.2
    let a ← absZC t
    X.ltZ T a

@[simp] lemma badPairC_val (T : ℤ) (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    (badPairC T p).val = decide (p.1 ≠ p.2 ∧ T < |dot p.1 p.2|) := by
  simp only [badPairC, val_bind, veqC_val]
  by_cases h : p.1 = p.2
  · simp [h]
  · simp [h]

/-- **The counted number of bad ordered pairs** of a list of points. -/
def odBadC (T : ℤ) (L : List (Fin d → ℤ)) : Cnt ℕ := do
  let P ← prodC L L
  countC (badPairC T) P

@[simp] lemma odBadC_val (T : ℤ) (L : List (Fin d → ℤ)) :
    (odBadC T L).val =
      ((L ×ˢ L).filter fun p => decide (p.1 ≠ p.2 ∧ T < |dot p.1 p.2|)).length := by
  simp only [odBadC, val_bind, prodC_val, countC_val, badPairC_val]

lemma odBadC_eq (T : ℤ) {L : List (Fin d → ℤ)} (hL : L.Nodup) :
    (odBadC T L).val = (odBad (fun x y : Fin d → ℤ => T < |dot x y|) L.toFinset).card := by
  rw [odBadC_val, card_odBad_eq _ hL]

lemma abs_dot_le {q : ℕ} (x y : Fin d → ℤ) (hx : ∀ i, |x i| ≤ q) (hy : ∀ i, |y i| ≤ q) :
    |dot x y| ≤ d * q ^ 2 := by
  unfold dot
  have h1 : |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ i, |x i * y i| ≤ ∑ _i : Fin d, ((q : ℤ) ^ 2) := Finset.sum_le_sum fun i _ => by
    rw [abs_mul, sq]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) (by positivity)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

lemma coord_lt {q d Z : ℕ} (hV : vecZ q d Z) {x : Fin d → ℤ} (hx : ∀ i, |x i| ≤ q) (i : Fin d) :
    |x i| < 2 ^ Z := by
  have := vecZ_q hV
  have h : (q : ℤ) < 2 ^ Z := by exact_mod_cast (show q < 2 ^ Z by omega)
  exact lt_of_le_of_lt (hx i) h

lemma badPairC_cost_le {q Z : ℕ} (hV : vecZ q d Z) (T : ℤ) (hT : |T| < 2 ^ Z)
    (p : (Fin d → ℤ) × (Fin d → ℤ)) (h1 : ∀ i, |p.1 i| ≤ q) (h2 : ∀ i, |p.2 i| ≤ q) :
    (badPairC T p).cost ≤ (3 * d + 3) * cB Z := by
  have hdq := vecZ_dq hV
  have hqe := vecZ_exp hV
  have a1 := veqC_cost_le p.1 p.2 (coord_lt hV h1) (coord_lt hV h2)
  simp only [badPairC, cost_bind]
  split
  · simp only [cost_pure]; nlinarith
  · have a2 := dotC_cost_le p.1 p.2 h1 h2 (B := q) (Z := Z) (by omega)
      (by rw [← sq]; omega)
    have hdot : |(dotC p.1 p.2).val| < 2 ^ Z := by
      rw [dotC_val]
      refine lt_of_le_of_lt (abs_dot_le p.1 p.2 h1 h2) ?_
      exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
    have a3 := absZC_cost_le hdot
    have hab : |(absZC (dotC p.1 p.2).val).val| < 2 ^ Z := by rw [absZC_val, abs_abs]; exact hdot
    have a4 := X.cZ_le hT hab
    simp only [cost_bind, X.ltZ_cost]
    nlinarith

lemma length_product_self {α : Type} (L : List α) : (L ×ˢ L).length = L.length ^ 2 := by
  rw [List.length_product, sq]

lemma odBadC_cost_le {q Z : ℕ} (hV : vecZ q d Z) (T : ℤ) (hT : |T| < 2 ^ Z)
    (L : List (Fin d → ℤ)) (hL : InCube q d L) (hLZ : L.length ^ 2 < 2 ^ Z) :
    (odBadC T L).cost ≤ L.length * (2 * L.length + 1) +
      L.length ^ 2 * ((3 * d + 4) * cB Z + 1) := by
  simp only [odBadC, cost_bind, prodC_val, prodC_cost]
  have h := countC_cost_le (badPairC T) (L ×ˢ L) (B := (3 * d + 3) * cB Z) (Z := Z)
    (fun p hp => by
      obtain ⟨a, b⟩ := p
      rw [List.mem_product] at hp
      exact badPairC_cost_le hV T hT _ (hL a hp.1) (hL b hp.2))
    (by rw [length_product_self]; exact hLZ)
  rw [length_product_self] at h
  refine le_trans (Nat.add_le_add_left h _) (le_of_eq ?_)
  ring

/-! ### The scan -/

/-- **The counted scan** (`Bank.scanMin` for the bad pairs `T < |x · y|` and `V = L.toFinset`):
the first point `u` of the list minimising the number of bad pairs of `L.erase u`. -/
def scanMinC (T : ℤ) (L : List (Fin d → ℤ)) : List (Fin d → ℤ) → Cnt (Option (Fin d → ℤ))
  | [] => pure none
  | u :: us => do
    let r ← scanMinC T L us
    tick 1
    match r with
    | none => pure (some u)
    | some v => do
      let Lu ← eraseC veqC L u
      let a ← odBadC T Lu
      let Lv ← eraseC veqC L v
      let b ← odBadC T Lv
      let c ← ltC b a
      pure (if c then some v else some u)

lemma eraseC_veqC_val (L : List (Fin d → ℤ)) (u : Fin d → ℤ) :
    (eraseC veqC L u).val = L.erase u :=
  eraseC_val veqC veqC_beq L u

lemma scanMinC_val (T : ℤ) {L : List (Fin d → ℤ)} (hL : L.Nodup) :
    ∀ us : List (Fin d → ℤ), (scanMinC T L us).val =
      scanMin (fun x y : Fin d → ℤ => T < |dot x y|) L.toFinset us
  | [] => rfl
  | u :: us => by
    simp only [scanMinC, val_bind, scanMin, ← scanMinC_val T hL us]
    rcases (scanMinC T L us).val with _ | v
    · rfl
    · simp only [val_bind, val_pure, ltC_val, eraseC_veqC_val]
      rw [odBadC_eq T (hL.erase u), odBadC_eq T (hL.erase v), ← toFinset_erase_of_nodup hL,
        ← toFinset_erase_of_nodup hL]
      by_cases hc : (odBad (fun x y : Fin d → ℤ => T < |dot x y|) (L.toFinset.erase v)).card <
          (odBad (fun x y : Fin d → ℤ => T < |dot x y|) (L.toFinset.erase u)).card
      · simp [hc, show ¬ (odBad (fun x y : Fin d → ℤ => T < |dot x y|)
          (L.toFinset.erase u)).card ≤ (odBad (fun x y : Fin d → ℤ => T < |dot x y|)
          (L.toFinset.erase v)).card by omega]
      · simp [hc, show (odBad (fun x y : Fin d → ℤ => T < |dot x y|)
          (L.toFinset.erase u)).card ≤ (odBad (fun x y : Fin d → ℤ => T < |dot x y|)
          (L.toFinset.erase v)).card by omega]

lemma scanMinC_mem (T : ℤ) (L : List (Fin d → ℤ)) :
    ∀ (us : List (Fin d → ℤ)) (v : Fin d → ℤ), (scanMinC T L us).val = some v → v ∈ us
  | [], v, hv => by simp [scanMinC] at hv
  | u :: us, v, hv => by
    simp only [scanMinC, val_bind] at hv
    rcases hr : (scanMinC T L us).val with _ | c
    · rw [hr] at hv
      simp only [val_pure, Option.some.injEq] at hv
      rw [← hv]; exact List.mem_cons_self
    · rw [hr] at hv
      simp only [val_bind, ltC_val, val_pure] at hv
      split_ifs at hv
      · rw [← Option.some.inj hv]
        exact List.mem_cons_of_mem _ (scanMinC_mem T L us c hr)
      · rw [← Option.some.inj hv]; exact List.mem_cons_self

/-- The cost of one step of the counted scan on a list of `n` points. -/
def scanStep (d n Z : ℕ) : ℕ :=
  1 + 2 * (n * (d * cB Z + 1)) + 2 * (n * (2 * n + 1) + n ^ 2 * ((3 * d + 4) * cB Z + 1)) + cB Z

lemma eraseC_cube_cost_le {q Z : ℕ} (hV : vecZ q d Z) (L : List (Fin d → ℤ)) (hL : InCube q d L)
    (u : Fin d → ℤ) (hu : ∀ i, |u i| ≤ q) :
    (eraseC veqC L u).cost ≤ L.length * (d * cB Z + 1) :=
  eraseC_cost_le veqC u L fun b hb => veqC_cost_le b u (coord_lt hV (hL b hb)) (coord_lt hV hu)

lemma inCube_erase {q : ℕ} {L : List (Fin d → ℤ)} (hL : InCube q d L) (u : Fin d → ℤ) :
    InCube q d (L.erase u) := fun x hx => hL x (List.mem_of_mem_erase hx)

lemma scanMinC_cost_le {q Z : ℕ} (hV : vecZ q d Z) (T : ℤ) (hT : |T| < 2 ^ Z)
    (L : List (Fin d → ℤ)) (hL : InCube q d L) (hLZ : L.length ^ 2 < 2 ^ Z) :
    ∀ us : List (Fin d → ℤ), InCube q d us →
      (scanMinC T L us).cost ≤ us.length * scanStep d L.length Z
  | [], _ => by simp [scanMinC]
  | u :: us, hus => by
    have ih := scanMinC_cost_le hV T hT L hL hLZ us fun x hx => hus x (List.mem_cons_of_mem _ hx)
    have hu := hus u List.mem_cons_self
    simp only [scanMinC, cost_bind, cost_tick, List.length_cons]
    rcases hr : (scanMinC T L us).val with _ | v
    · simp only [cost_pure]
      have : 1 ≤ scanStep d L.length Z := by unfold scanStep; omega
      nlinarith
    · have hv := hus v (List.mem_cons_of_mem _ (scanMinC_mem T L us v hr))
      simp only [cost_bind, cost_pure, ltC_cost, eraseC_veqC_val]
      have e1 := eraseC_cube_cost_le hV L hL u hu
      have e2 := eraseC_cube_cost_le hV L hL v hv
      have hlu : (L.erase u).length ≤ L.length := List.length_erase_le
      have hlv : (L.erase v).length ≤ L.length := List.length_erase_le
      have o1 := odBadC_cost_le hV T hT (L.erase u) (inCube_erase hL u)
        (lt_of_le_of_lt (Nat.pow_le_pow_left hlu 2) hLZ)
      have o2 := odBadC_cost_le hV T hT (L.erase v) (inCube_erase hL v)
        (lt_of_le_of_lt (Nat.pow_le_pow_left hlv 2) hLZ)
      have hcu : (odBadC T (L.erase u)).val < 2 ^ Z := by
        rw [odBadC_val]
        refine lt_of_le_of_lt (List.length_filter_le _ _) ?_
        rw [length_product_self]
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hlu 2) hLZ
      have hcv : (odBadC T (L.erase v)).val < 2 ^ Z := by
        rw [odBadC_val]
        refine lt_of_le_of_lt (List.length_filter_le _ _) ?_
        rw [length_product_self]
        exact lt_of_le_of_lt (Nat.pow_le_pow_left hlv 2) hLZ
      have c1 := cN_le_cB hcv hcu
      have m1 : (L.erase u).length * (2 * (L.erase u).length + 1) +
          (L.erase u).length ^ 2 * ((3 * d + 4) * cB Z + 1) ≤
          L.length * (2 * L.length + 1) + L.length ^ 2 * ((3 * d + 4) * cB Z + 1) := by
        have := Nat.pow_le_pow_left hlu 2
        have : (L.erase u).length * (2 * (L.erase u).length + 1) ≤
            L.length * (2 * L.length + 1) := Nat.mul_le_mul hlu (by omega)
        have : (L.erase u).length ^ 2 * ((3 * d + 4) * cB Z + 1) ≤
            L.length ^ 2 * ((3 * d + 4) * cB Z + 1) := Nat.mul_le_mul_right _ (by assumption)
        omega
      have m2 : (L.erase v).length * (2 * (L.erase v).length + 1) +
          (L.erase v).length ^ 2 * ((3 * d + 4) * cB Z + 1) ≤
          L.length * (2 * L.length + 1) + L.length ^ 2 * ((3 * d + 4) * cB Z + 1) := by
        have := Nat.pow_le_pow_left hlv 2
        have : (L.erase v).length * (2 * (L.erase v).length + 1) ≤
            L.length * (2 * L.length + 1) := Nat.mul_le_mul hlv (by omega)
        have : (L.erase v).length ^ 2 * ((3 * d + 4) * cB Z + 1) ≤
            L.length ^ 2 * ((3 * d + 4) * cB Z + 1) := Nat.mul_le_mul_right _ (by assumption)
        omega
      have hst : scanStep d L.length Z = 1 + 2 * (L.length * (d * cB Z + 1)) +
          2 * (L.length * (2 * L.length + 1) + L.length ^ 2 * ((3 * d + 4) * cB Z + 1)) + cB Z :=
        rfl
      have e : (us.length + 1) * scanStep d L.length Z =
          us.length * scanStep d L.length Z + scanStep d L.length Z := by ring
      rw [e]
      omega

/-! ### The deletion -/

/-- **The counted deletion** (`Bank.greedy`): `k` deletions of the scanned point. -/
def greedyC (T : ℤ) : ℕ → List (Fin d → ℤ) → Cnt (List (Fin d → ℤ))
  | 0, l => pure l
  | k + 1, l => do
    let s ← scanMinC T l l
    match s with
    | none => pure l
    | some u => do
      let l' ← eraseC veqC l u
      greedyC T k l'

lemma greedyC_val (T : ℤ) : ∀ (k : ℕ) (l : List (Fin d → ℤ)), l.Nodup →
    (greedyC T k l).val = greedy (fun x y : Fin d → ℤ => T < |dot x y|) k l
  | 0, _, _ => rfl
  | k + 1, l, hl => by
    simp only [greedyC, val_bind, greedy, scanMinC_val T hl l]
    rcases scanMin (fun x y : Fin d → ℤ => T < |dot x y|) l.toFinset l with _ | u
    · rfl
    · simp only [val_bind, eraseC_veqC_val]
      exact greedyC_val T k (l.erase u) (hl.erase u)

lemma scanStep_le (d n Z : ℕ) (hn : 1 ≤ n) :
    n * scanStep d n Z + n * (d * cB Z + 1) ≤ n ^ 3 * (9 * d + 21) * (cB Z + 1) := by
  unfold scanStep
  have h1 : n ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hc := four_le_cB Z
  generalize cB Z = c at *
  nlinarith [Nat.mul_le_mul_left (d * c) h1, Nat.mul_le_mul_left (d * c) h2,
    Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_left (d * c) (le_trans h1 h2)]

lemma greedyC_cost_le {q Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (T : ℤ)
    (hT : |T| < 2 ^ Z) : ∀ (k : ℕ) (l : List (Fin d → ℤ)), l.Nodup → InCube q d l →
      l.length ^ 2 < 2 ^ Z →
      (greedyC T k l).cost ≤ BankD.greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d k l * w
  | 0, _, _, _, _ => by simp [greedyC]
  | k + 1, l, hl, hc, hZ => by
    simp only [greedyC, cost_bind, BankD.greedyCnt]
    have hs := scanMinC_cost_le hV T hT l hc hZ l hc
    rw [scanMinC_val T hl l] at *
    have hsc : BankD.scanOps d l.length * w ≥ l.length * scanStep d l.length Z +
        l.length * (d * cB Z + 1) := by
      rcases Nat.eq_zero_or_pos l.length with h0 | hpos
      · rw [h0]; unfold BankD.scanOps; simp
      · have := scanStep_le d l.length Z hpos
        unfold BankD.scanOps BankD.vOp
        have h2 : l.length ^ 3 * (9 * d + 21) * (cB Z + 1) ≤
            (l.length ^ 3 * (8 * (2 * d + 2) + 10) + 1) * w := by
          have : l.length ^ 3 * (9 * d + 21) ≤ l.length ^ 3 * (8 * (2 * d + 2) + 10) :=
            Nat.mul_le_mul_left _ (by omega)
          calc l.length ^ 3 * (9 * d + 21) * (cB Z + 1)
              ≤ l.length ^ 3 * (8 * (2 * d + 2) + 10) * w := Nat.mul_le_mul this hw
            _ ≤ (l.length ^ 3 * (8 * (2 * d + 2) + 10) + 1) * w :=
              Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
    rcases hm : scanMin (fun x y : Fin d → ℤ => T < |dot x y|) l.toFinset l with _ | u
    · simp only [cost_pure, Nat.add_zero]
      omega
    · have hu : u ∈ l := by
        have := scanMinC_mem T l l u (by rw [scanMinC_val T hl l]; exact hm)
        exact this
      simp only [cost_bind, eraseC_veqC_val]
      have e1 := eraseC_cube_cost_le hV l hc u (hc u hu)
      have ih := greedyC_cost_le hV hw T hT k (l.erase u) (hl.erase u) (inCube_erase hc u)
        (lt_of_le_of_lt (Nat.pow_le_pow_left List.length_erase_le 2) hZ)
      have e : (BankD.scanOps d l.length + BankD.greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|)
          d k (l.erase u)) * w = BankD.scanOps d l.length * w +
          BankD.greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d k (l.erase u) * w := by ring
      rw [e]
      omega

/-! ### The points -/

/-- **The counted points of the bank** (`BankD.ptsL`): the sphere points, their number, and
`#sphL − R` deletions. -/
def ptsLC (q d : ℕ) (T : ℤ) (R : ℕ) : Cnt (List (Fin d → ℤ)) := do
  let S ← sphLC q d
  let n ← lenC S
  let k ← subC n R
  greedyC T k S

@[simp] lemma ptsLC_val (q d : ℕ) (T : ℤ) (R : ℕ) : (ptsLC q d T R).val = BankD.ptsL q d T R := by
  simp only [ptsLC, val_bind, sphLC_val, lenC_val, subC_val]
  exact greedyC_val T _ _ (BankD.nodup_sphL q d)

lemma inCube_ptsL (q d : ℕ) (T : ℤ) (R : ℕ) : InCube q d (BankD.ptsL q d T R) := fun x hx =>
  inCube_sphL q d x ((BankD.ptsL_sublist q d T R).subset hx)

lemma ptsLC_cost_le {q Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (T : ℤ)
    (hT : |T| < 2 ^ Z) (R : ℕ) (hN : ((2 * q + 1) ^ d) ^ 2 < 2 ^ Z) (hR : R < 2 ^ Z) :
    (ptsLC q d T R).cost ≤ BankD.ptsOps q d T R * w := by
  have hN1 : (2 * q + 1) ^ d < 2 ^ Z := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) hN
  have h1 := sphLC_cost_le hV hw hN1
  simp only [ptsLC, cost_bind, sphLC_val, lenC_val, subC_cost, subC_val]
  have hS := BankD.length_sphL_le q d
  have h2 : (lenC (BankD.sphL q d)).cost ≤ (BankD.sphL q d).length * cB Z :=
    lenC_cost_le (by omega)
  have h3 : cN (BankD.sphL q d).length R ≤ cB Z := cN_le_cB (by omega) hR
  have h4 := greedyC_cost_le hV hw T hT ((BankD.sphL q d).length - R) (BankD.sphL q d)
    (BankD.nodup_sphL q d) (inCube_sphL q d)
    (lt_of_le_of_lt (Nat.pow_le_pow_left hS 2) hN)
  unfold BankD.ptsOps
  have h5 : (BankD.sphL q d).length * cB Z ≤ (BankD.sphL q d).length * w :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (BankD.sphLOps q d + (BankD.sphL q d).length + 2 +
      BankD.greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d ((BankD.sphL q d).length - R)
        (BankD.sphL q d)) * w = BankD.sphLOps q d * w + (BankD.sphL q d).length * w + 2 * w +
      BankD.greedyCnt (fun x y : Fin d → ℤ => T < |dot x y|) d ((BankD.sphL q d).length - R)
        (BankD.sphL q d) * w := by ring
  rw [e]
  omega

/-! ### The conflict of the colouring -/

/-- **The counted conflict of two points** (`BankD.ballConf`): `sqn (x − y) ≤ 4T`. -/
def ballConfC (T : ℤ) (x y : Fin d → ℤ) : Cnt Bool := do
  let z ← vsubC x y
  let s ← sqnC z
  let t ← X.mulZ 4 T
  X.leZ s t

@[simp] lemma ballConfC_val (T : ℤ) (x y : Fin d → ℤ) :
    (ballConfC T x y).val = BankD.ballConf T x y := by
  simp only [ballConfC, val_bind, vsubC_val, sqnC_val, X.mulZ_val, X.leZ_val, BankD.ballConf]

lemma ballConfC_cost_le {q Z : ℕ} (hV : vecZ q d Z) (T : ℤ) (hT : |4 * T| < 2 ^ Z)
    (x y : Fin d → ℤ) (hx : ∀ i, |x i| ≤ q) (hy : ∀ i, |y i| ≤ q) :
    (ballConfC T x y).cost ≤ 2 * BankD.vOp d * (cB Z + 1) := by
  have hqe := vecZ_exp hV
  have h1 := vsubC_cost_le x y (coord_lt hV hx) (coord_lt hV hy)
  have hz : ∀ i, |(x - y) i| ≤ 2 * q := fun i => by
    rw [Pi.sub_apply]
    have := abs_sub (x i) (y i)
    have a := hx i
    have b := hy i
    linarith
  have h2 := sqnC_cost_le (x - y) hz (B := 2 * q) (Z := Z) (by omega)
    (by have : d * (2 * q * (2 * q)) = 4 * (d * q ^ 2) := by ring
        rw [this]; omega)
  have hs : |sqn (x - y)| < 2 ^ Z := by
    refine lt_of_le_of_lt (sqn_le_cube (q := 2 * q) (x - y) (by exact_mod_cast hz)) ?_
    have : d * (2 * q) ^ 2 < 2 ^ Z := by
      have : d * (2 * q) ^ 2 = 4 * (d * q ^ 2) := by ring
      omega
    exact_mod_cast this
  have h4 : |(4 : ℤ)| < 2 ^ Z := by
    have : (4 : ℤ) < 2 ^ Z := by exact_mod_cast (show 4 < 2 ^ Z by omega)
    rwa [abs_of_nonneg (by norm_num)]
  have hT' : |T| < 2 ^ Z := by
    have : |T| ≤ |4 * T| := by rw [abs_mul]; norm_num; nlinarith [abs_nonneg T]
    linarith
  have h3 := X.cZ_le h4 hT'
  simp only [ballConfC, cost_bind, vsubC_val, sqnC_val, X.mulZ_cost, X.mulZ_val, X.leZ_cost]
  have h5 := X.cZ_le hs hT
  unfold BankD.vOp
  nlinarith

end Plan

end Gen

end Graded
