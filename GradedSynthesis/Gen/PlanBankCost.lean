import GradedSynthesis.Gen.PlanBank

/-!
# The cost of the counted bank search of Lemma 6.2

The counted deterministic bank `bankDC` (`Gen/PlanBank.lean`) costs at most `w` bit operations
per operation of the count `BankD.bankOps` of `BankD/Ops.lean`, where `w ≥ cB Z + 1` is the
cost of one operation on numbers below `2^Z` together with one step:

* `edgesLC_cost_le` (`edgesOps`), `keyEC_cost_le` (`keyOps`), `classesLC_cost_le`
  (`groupByOps`), `binSzFC_cost_le` (`binSzFOps`), `refineSC_cost_le` (`refineOps`),
  `refinedLC_cost_le` (`refinedOps`), `chunks_cost_le` (`chunkOps`);
* **`bankDC_cost_le`**: `cost (bankDC q d T R M h) ≤ bankOps q d T R M h · w` when the
  numbers of the construction stay below `2^Z` (`vecZ q d Z` and `4 X² < 2^Z` for
  `X = (2q + 1)^d + R + M h + 1`).

The search (`searchBankC_cost_le`) adds one step per candidate, which is charged by the count
`BankD.searchOps` of `BankD/SearchOps.lean`, and the loops over the sizes and dimensions.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Algo Graded.Bank

/-! ### Helpers -/

lemma colOf_lt {α : Type} [DecidableEq α] {B : ℕ} (hB : 0 < B) :
    ∀ (A : List (α × ℕ)) (x : α), (∀ p ∈ A, p.2 < B) → BankD.colOf A x < B
  | [], _, _ => hB
  | p :: A, x, h => by
    unfold BankD.colOf
    split_ifs
    · exact h p List.mem_cons_self
    · exact colOf_lt hB A x fun p' hp' => h p' (List.mem_cons_of_mem _ hp')

lemma getD_inCube {q d : ℕ} {P : List (Fin d → ℤ)} (hP : InCube q d P) (a : ℕ) (i : Fin d) :
    |(P.getD a 0) i| ≤ q := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : P[a]? with _ | x
  · simp
  · simp only [Option.getD_some]
    exact hP x (List.mem_of_getElem? h) i

lemma phiC_cost_le {d R : ℕ} (P : List (Fin d → ℤ)) (a : Fin R) : (phiC P a).cost ≤ R :=
  le_trans (Gen.Bank.nthC_cost_le 0 P a.1) a.2

/-! ### Edges and classes -/

section Classes

variable {q d Z w : ℕ}

lemma edgesLC_cost_le (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (R : ℕ) (P : List (Fin d → ℤ))
    (hP : InCube q d P) (T : ℤ) (hT : |T| < 2 ^ Z) :
    (edgesLC R P T).cost ≤ BankD.edgesOps R d * w := by
  have hqe := vecZ_exp hV
  have hf := filterC_cost_le (fun e : Fin R × Fin R => do
      let x ← phiC P e.1
      let y ← phiC P e.2
      let t ← dotC x y
      let a ← absZC t
      X.leZ a T) (List.finRange R ×ˢ List.finRange R) (B := 2 * R + (2 * d + 3) * cB Z)
    (fun e _ => by
      simp only [cost_bind, X.leZ_cost, phiC_val, dotC_val, absZC_val]
      have a1 := phiC_cost_le P e.1
      have a2 := phiC_cost_le P e.2
      have a3 := dotC_cost_le (P.getD e.1 0) (P.getD e.2 0) (getD_inCube hP e.1)
        (getD_inCube hP e.2) (B := q) (Z := Z) (by omega) (by rw [← sq]; omega)
      have hdot : |dot (P.getD e.1 0) (P.getD e.2 0)| < 2 ^ Z := by
        refine lt_of_le_of_lt (abs_dot_le _ _ (getD_inCube hP e.1) (getD_inCube hP e.2)) ?_
        exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
      have a4 := absZC_cost_le hdot
      have a5 := X.cZ_le (by rw [abs_abs]; exact hdot) hT
      nlinarith)
  rw [List.length_product, List.length_finRange] at hf
  simp only [edgesLC, cost_bind, finRangeC_cost, finRangeC_val, prodC_cost, prodC_val,
    List.length_finRange]
  unfold BankD.edgesOps BankD.vOp
  have hc : cB Z + 1 ≤ w := hw
  generalize cB Z = c at hf hc
  have e1 : R * R * (2 * R + (2 * d + 3) * c + 1) ≤ R ^ 2 * ((2 * R + 2 * d + 4) * w) := by
    rw [← sq]
    apply Nat.mul_le_mul_left
    nlinarith
  have hw1 : 1 ≤ w := by omega
  nlinarith [Nat.mul_le_mul_left R hw1, Nat.mul_le_mul_left (R ^ 2) hw1]

lemma keyEC_cost_le (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) {R : ℕ} (P : List (Fin d → ℤ))
    (hP : InCube q d P) (A : List ((Fin d → ℤ) × ℕ)) (hA : A.length = R)
    (hAc : ∀ p ∈ A, ∀ i, |p.1 i| ≤ q) (e : Fin R × Fin R) :
    (keyEC P A e).cost ≤ BankD.keyOps R d * w := by
  have hqe := vecZ_exp hV
  simp only [keyEC, cost_bind, cost_pure, phiC_val]
  have a1 := phiC_cost_le P e.1
  have a2 := phiC_cost_le P e.2
  have a3 := vaddC_cost_le (P.getD e.1 0) (P.getD e.2 0) (coord_lt hV (getD_inCube hP e.1))
    (coord_lt hV (getD_inCube hP e.2))
  have a4 := colOfC_cost_le veqC (P.getD e.1 0) A (B := d * cB Z) fun p hp =>
    veqC_cost_le p.1 _ (coord_lt hV (hAc p hp)) (coord_lt hV (getD_inCube hP e.1))
  rw [hA] at a4
  unfold BankD.keyOps BankD.vOp
  have hc : cB Z + 1 ≤ w := hw
  generalize cB Z = c at a3 a4 hc
  nlinarith [Nat.zero_le (R * w), Nat.zero_le (d * w), Nat.zero_le (R * d * w),
    Nat.mul_le_mul_left (R * d) hc, Nat.mul_le_mul_left d hc]

lemma keqC_cost_le (hw : cB Z + 1 ≤ w) (k k' : (Fin d → ℤ) × ℕ) (h1 : ∀ i, |k.1 i| < 2 ^ Z)
    (h2 : ∀ i, |k'.1 i| < 2 ^ Z) (h3 : k.2 < 2 ^ Z) (h4 : k'.2 < 2 ^ Z) :
    (keqC k k').cost ≤ (BankD.vOp d + 2) * w := by
  simp only [keqC, cost_bind, eqN_cost, cost_pure]
  have a1 := veqC_cost_le k.1 k'.1 h1 h2
  have a2 := cN_le_cB h3 h4
  unfold BankD.vOp
  nlinarith

end Classes

/-- The keys of the edges have coordinates at most `2q` and colours below `2^Z`. -/
lemma classesLC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (R : ℕ)
    (P : List (Fin d → ℤ)) (hP : InCube q d P) (A : List ((Fin d → ℤ) × ℕ))
    (hA : A.length = R) (hAc : ∀ p ∈ A, ∀ i, |p.1 i| ≤ q) (hAs : ∀ p ∈ A, p.2 < 2 ^ Z)
    (T : ℤ) (hT : |T| < 2 ^ Z) :
    (classesLC R P A T).cost ≤ (BankD.edgesOps R d + BankD.groupByOps (BankD.keyOps R d)
      (BankD.vOp d + 2) (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length) * w := by
  have hqe := vecZ_exp hV
  simp only [classesLC, cost_bind]
  have h1 := edgesLC_cost_le hV hw R P hP T hT
  have hw2 : 2 ≤ w := by have := four_le_cB Z; omega
  have h2 := groupByC_cost_le (keyEC P A) keqC (edgesLC R P T).val (kc := BankD.keyOps R d)
    (ck := BankD.vOp d + 2) hw2 (fun e _ => keyEC_cost_le hV hw P hP A hA hAc e) (by
      intro x _ y _
      rw [keyEC_val, keyEC_val]
      have hk : ∀ e : Fin R × Fin R, ∀ i,
          |(BankD.keyE (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) e).1 i| < 2 ^ Z := by
        intro e i
        simp only [BankD.keyE, Pi.add_apply]
        have a1 := getD_inCube hP e.1 i
        have a2 := getD_inCube hP e.2 i
        have h3 : (2 * q : ℤ) < 2 ^ Z := by exact_mod_cast (show 2 * q < 2 ^ Z by omega)
        have := abs_add_le ((P.getD e.1 0) i) ((P.getD e.2 0) i)
        linarith
      have hc : ∀ e : Fin R × Fin R,
          (BankD.keyE (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) e).2 < 2 ^ Z := fun e =>
        colOf_lt (Nat.two_pow_pos Z) A _ hAs
      exact keqC_cost_le hw _ _ (hk x) (hk y) (hc x) (hc y))
  rw [edgesLC_val] at h2
  rw [edgesLC_val]
  have e : (BankD.edgesOps R d + BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
      (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length) * w = BankD.edgesOps R d * w +
      BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
        (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length * w := by ring
  rw [e]
  omega

/-! ### The bin size -/

lemma kBFromC_cost_le (R : ℕ) {Z : ℕ} (hZ : 4 * R + 2 < 2 ^ Z) :
    ∀ f k, k * 2 ^ k ≤ R → (kBFromC R f k (2 ^ k)).cost ≤ f * (4 * cB Z)
  | 0, _, _ => by simp [kBFromC]
  | f + 1, k, hk => by
    have hp : 2 ^ k ≤ R + 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · have := Nat.le_mul_of_pos_left (2 ^ k) hpos; omega
    have hkR : k ≤ R + 1 := le_trans Nat.lt_two_pow_self.le hp
    have hx : (k + 1) * (2 ^ k + 2 ^ k) ≤ 4 * R + 2 := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; simp
      · have h2 := Nat.mul_le_mul_right (2 ^ k) (show k + 1 ≤ 2 * k by omega)
        have : (k + 1) * (2 ^ k + 2 ^ k) ≤ 4 * (k * 2 ^ k) := by
          calc (k + 1) * (2 ^ k + 2 ^ k) = 2 * ((k + 1) * 2 ^ k) := by ring
            _ ≤ 2 * (2 * k * 2 ^ k) := Nat.mul_le_mul_left _ h2
            _ = 4 * (k * 2 ^ k) := by ring
        omega
    simp only [kBFromC, cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, ltC_cost, ltC_val]
    have c1 : cN k 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c2 : cN (2 ^ k) (2 ^ k) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c3 : cN (k + 1) (2 ^ k + 2 ^ k) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have c4 : cN R ((k + 1) * (2 ^ k + 2 ^ k)) ≤ cB Z := cN_le_cB (by omega) (by omega)
    split
    · simp only [cost_pure]; nlinarith
    · rename_i hc
      have hc' : (k + 1) * 2 ^ (k + 1) ≤ R := by
        rw [pow_succ]
        have : ¬ R < (k + 1) * (2 ^ k + 2 ^ k) := by simpa using hc
        have e : 2 ^ k * 2 = 2 ^ k + 2 ^ k := by ring
        rw [e]; omega
      have ih := kBFromC_cost_le R hZ f (k + 1) hc'
      rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring] at c3 c4 ⊢
      nlinarith

lemma pow2C_cost_le' {Z : ℕ} : ∀ k, 2 ^ k < 2 ^ Z → (pow2C k).cost ≤ k * cB Z
  | 0, _ => by simp [pow2C]
  | k + 1, h => by
    simp only [pow2C, cost_bind, addN_cost, pow2C_val]
    have h1 : 2 ^ k < 2 ^ Z :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) h
    have := pow2C_cost_le' k h1
    have := cN_le_cB h1 h1
    nlinarith

lemma two_pow_kB_le (R : ℕ) : 2 ^ BankD.kB R ≤ R + 1 := by
  have h := BankD.kB_mul_two_pow_le R
  rcases Nat.eq_zero_or_pos (BankD.kB R) with h0 | hpos
  · rw [h0]; simp
  · have := Nat.le_mul_of_pos_left (2 ^ BankD.kB R) hpos; omega

lemma binSz_le_self (R : ℕ) : BankD.binSz R ≤ R := by
  unfold BankD.binSz
  have hB := BankD.binsOf_pos R
  apply Nat.div_le_of_le_mul
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0; simp [BankD.binsOf, BankD.kB]
  · have : BankD.binsOf R + R ≤ BankD.binsOf R * R + 1 := by nlinarith
    omega

lemma binSzFC_cost_le {Z w : ℕ} (hw : cB Z + 1 ≤ w) (R : ℕ) (hZ : 4 * R + 2 < 2 ^ Z) :
    (binSzFC R).cost ≤ BankD.binSzFOps R * w := by
  have h1 := kBFromC_cost_le R hZ R 0 (by simp)
  simp only [pow_zero] at h1
  have hk : BankD.kBFrom R R 0 1 = BankD.kB R := by
    rw [← BankD.kBScan_eq]; rfl
  have hB := two_pow_kB_le R
  have hkR : BankD.kB R ≤ R := Nat.findGreatest_le R
  simp only [binSzFC, cost_bind, kBFromC_val, hk, pow2C_val, addN_cost, addN_val, subC_cost,
    subC_val, divC_cost]
  have h2 := pow2C_cost_le' (Z := Z) (BankD.kB R) (by omega)
  have c1 : cN R (2 ^ BankD.kB R) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN (R + 2 ^ BankD.kB R) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (R + 2 ^ BankD.kB R - 1) (2 ^ BankD.kB R) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have h3 : BankD.kB R * cB Z ≤ R * cB Z := Nat.mul_le_mul_right _ hkR
  unfold BankD.binSzFOps
  nlinarith

/-! ### Refined classes -/

lemma binConfSC_cost_le {Z w R : ℕ} (hw : cB Z + 1 ≤ w) (hR : R < 2 ^ Z) (s : ℕ)
    (hs : s < 2 ^ Z) (e e' : Fin R × Fin R) : (binConfSC s e e').cost ≤ 7 * w := by
  simp only [binConfSC, cost_bind, divC_cost, divC_val, eqN_cost, cost_pure]
  have h1 : (e.1 : ℕ) < 2 ^ Z := lt_trans e.1.2 hR
  have h2 : (e.2 : ℕ) < 2 ^ Z := lt_trans e.2.2 hR
  have h1' : (e'.1 : ℕ) < 2 ^ Z := lt_trans e'.1.2 hR
  have h2' : (e'.2 : ℕ) < 2 ^ Z := lt_trans e'.2.2 hR
  have d1 := cN_le_cB h1 hs
  have d2 := cN_le_cB h1' hs
  have d3 := cN_le_cB h2 hs
  have d4 := cN_le_cB h2' hs
  have q1 : (e.1 : ℕ) / s < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) h1
  have q2 : (e'.1 : ℕ) / s < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) h1'
  have q3 : (e.2 : ℕ) / s < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) h2
  have q4 : (e'.2 : ℕ) / s < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) h2'
  have d5 := cN_le_cB q1 q2
  have d6 := cN_le_cB q3 q4
  omega

lemma eqEC_cost_le {Z R : ℕ} (hR : R < 2 ^ Z) (e e' : Fin R × Fin R) :
    (eqEC e e').cost ≤ 2 * cB Z := by
  simp only [eqEC, cost_bind, eqN_cost, cost_pure]
  have d1 := cN_le_cB (lt_trans e.1.2 hR) (lt_trans e'.1.2 hR)
  have d2 := cN_le_cB (lt_trans e.2.2 hR) (lt_trans e'.2.2 hR)
  omega

lemma refineSC_cost_le {Z w R : ℕ} (hw : cB Z + 1 ≤ w) (hR : R < 2 ^ Z) (s : ℕ)
    (hs : s < 2 ^ Z) (C : List (Fin R × Fin R)) (hC : C.length + 1 < 2 ^ Z) :
    (refineSC s C).cost ≤ BankD.refineOps C * w := by
  simp only [refineSC, cost_bind]
  have h1 := gcolLC_cost_le (binConfSC s) (cc := 7) hw C
    (fun x _ y _ => binConfSC_cost_le hw hR s hs x y) hC
  set A := (gcolLC (binConfSC s) C).val with hA
  have hAl : A.length = C.length := length_gcolLC _ C
  have hAs : ∀ p ∈ A, p.2 < 2 ^ Z := fun p hp => by
    have := gcolLC_snd_lt (binConfSC s) C p hp; omega
  have hw2 : 2 ≤ w := by have := four_le_cB Z; omega
  have h2 := groupByC_cost_le (fun e => colOfC eqEC A e) (fun a b => eqN a b) C
    (kc := 3 * C.length + 1) (ck := 1) hw2 (fun e _ => by
      have := colOfC_cost_le eqEC e A (B := 2 * cB Z) fun p _ => eqEC_cost_le hR p.1 e
      rw [hAl] at this
      nlinarith) (fun x _ y _ => by
      simp only [eqN_cost, colOfC_val eqEC eqEC_val]
      have := cN_le_cB (colOf_lt (Nat.two_pow_pos Z) A x hAs) (colOf_lt (Nat.two_pow_pos Z) A y hAs)
      omega)
  unfold BankD.refineOps
  have e : (BankD.gcolOps 7 C + BankD.groupByOps (3 * C.length + 1) 1 C.length) * w =
      BankD.gcolOps 7 C * w + BankD.groupByOps (3 * C.length + 1) 1 C.length * w := by ring
  rw [e]
  omega

lemma flatMap_refineSC_cost_le {Z w R : ℕ} (hw : cB Z + 1 ≤ w) (hR : R < 2 ^ Z) :
    ∀ cls : List (List (Fin R × Fin R)), (∀ C ∈ cls, C.length + 1 < 2 ^ Z) →
      (flatMapC (refineSC (BankD.binSz R)) cls).cost ≤ BankD.refinedOps R cls * w
  | [], _ => by simp [flatMapC, BankD.refinedOps]
  | C :: cls, h => by
    have hs : BankD.binSz R < 2 ^ Z := lt_of_le_of_lt (binSz_le_self R) hR
    have h1 := refineSC_cost_le hw hR (BankD.binSz R) hs C (h C List.mem_cons_self)
    have ih := flatMap_refineSC_cost_le hw hR cls fun C' hC' => h C' (List.mem_cons_of_mem _ hC')
    simp only [flatMapC, cost_bind, appendC_cost, BankD.refinedOps, refineSC_val]
    have hl : (BankD.refineS (BankD.binSz R) C).length = (BankD.refineL R C).length := rfl
    have hw1 : 1 ≤ w := by omega
    rw [hl]
    have e : (BankD.refineOps C + (BankD.refineL R C).length + 1 + BankD.refinedOps R cls) * w =
        BankD.refineOps C * w + ((BankD.refineL R C).length + 1) * w +
          BankD.refinedOps R cls * w := by ring
    rw [e]
    have : (BankD.refineL R C).length + 1 ≤ ((BankD.refineL R C).length + 1) * w :=
      Nat.le_mul_of_pos_right _ hw1
    omega

lemma refinedLC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (R : ℕ)
    (P : List (Fin d → ℤ)) (hP : InCube q d P) (A : List ((Fin d → ℤ) × ℕ))
    (hA : A.length = R) (hAc : ∀ p ∈ A, ∀ i, |p.1 i| ≤ q) (hAs : ∀ p ∈ A, p.2 < 2 ^ Z)
    (T : ℤ) (hT : |T| < 2 ^ Z) (hRZ : 4 * R ^ 2 + 2 < 2 ^ Z) :
    (refinedLC R P A T).cost ≤ (BankD.binSzFOps R + BankD.edgesOps R d +
      BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
        (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length +
      BankD.refinedOps R (BankD.classesL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T)) *
        w := by
  have hRR : R ≤ R ^ 2 := Nat.le_self_pow (by norm_num) R
  have hR : R < 2 ^ Z := by omega
  have h4R : 4 * R + 2 < 2 ^ Z := by omega
  simp only [refinedLC, cost_bind, binSzFC_val]
  have h1 := binSzFC_cost_le hw R h4R
  have h2 := classesLC_cost_le hV hw R P hP A hA hAc hAs T hT
  rw [classesLC_val]
  have hE := BankD.length_edgesL_le (fun a : Fin R => P.getD a.1 0) T
  have h3 := flatMap_refineSC_cost_le hw hR
    (BankD.classesL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T) (fun C hC => by
      have := (BankD.sublist_of_mem_groupBy hC).length_le
      omega)
  have e : (BankD.binSzFOps R + BankD.edgesOps R d +
      BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
        (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length +
      BankD.refinedOps R (BankD.classesL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T)) *
        w = BankD.binSzFOps R * w + (BankD.edgesOps R d +
      BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
        (BankD.edgesL (fun a : Fin R => P.getD a.1 0) T).length) * w +
      BankD.refinedOps R (BankD.classesL (fun a : Fin R => P.getD a.1 0) (BankD.colOf A) T) *
        w := by ring
  rw [e]
  omega

/-! ### Groups -/

lemma chunks_cost_le {Z w R : ℕ} (hw : cB Z + 1 ≤ w) (h : ℕ) (hh : h < 2 ^ Z) :
    ∀ rf : List (List (Fin R × Fin R)), (∀ C ∈ rf, C.length < 2 ^ Z) →
      (rf.map fun C => C.length / h).sum < 2 ^ Z →
      (mapC (chunkCntC h) rf).cost + (sumNC (rf.map fun C => C.length / h)).cost +
        (flatMapC (chunkTabC h) rf).cost + 1 ≤ BankD.chunkOps rf * w
  | [], _, _ => by
    simp only [mapC, sumNC, flatMapC, cost_pure, List.map_nil, BankD.chunkOps]
    omega
  | C :: rf, hC, hs => by
    have hC0 := hC C List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hs
    have hS' : (rf.map fun C => C.length / h).sum < 2 ^ Z :=
      lt_of_le_of_lt (Nat.le_add_left _ _) hs
    set k := C.length / h with hkdef
    set S := (rf.map fun C => C.length / h).sum with hS
    have ih := chunks_cost_le hw h hh rf (fun C' h' => hC C' (List.mem_cons_of_mem _ h')) hS'
    simp only [mapC, flatMapC, List.map_cons, sumNC, cost_bind, cost_tick, cost_pure,
      appendC_cost, BankD.chunkOps, sumNC_val, chunkTabC_val, addN_cost]
    rw [← hS, ← hkdef]
    have a1 : (chunkCntC h C).cost ≤ C.length * cB Z + cB Z := by
      simp only [chunkCntC, cost_bind, divC_cost, lenC_val]
      have := lenC_cost_le (l := C) hC0
      have := cN_le_cB hC0 hh
      omega
    have hk : k * h ≤ C.length := Nat.div_mul_le_self _ _
    have hkZ : k < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hC0
    have a2 : (chunkTabC h C).cost ≤ C.length * cB Z + 2 * cB Z + (C.length + 1) := by
      simp only [chunkTabC, cost_bind, divC_cost, mulC_cost, lenC_val, divC_val, mulC_val]
      rw [← hkdef]
      have := lenC_cost_le (l := C) hC0
      have := cN_le_cB hC0 hh
      have := cN_le_cB hkZ hh
      have := takePrC_cost_le (k * h) C
      omega
    have a3 : cN k S ≤ cB Z := cN_le_cB hkZ hS'
    have a4 : ((C.take (k * h)).map pr).length ≤ C.length := by
      rw [List.length_map]; exact List.length_take_le' _ _
    have e : (3 * C.length + 4 + BankD.chunkOps rf) * w =
        3 * (C.length * w) + 4 * w + BankD.chunkOps rf * w := by ring
    have hcw : C.length * cB Z + C.length ≤ C.length * w := by
      have := Nat.mul_le_mul_left C.length hw; nlinarith
    rw [e]
    omega

lemma length_groupsL_eq {d R : ℕ} (h : ℕ) (φ : Fin R → (Fin d → ℤ)) (col : (Fin d → ℤ) → ℕ)
    (T : ℤ) : (BankD.groupsL h φ col T).length =
      ((BankD.refinedL φ col T).map fun C => C.length / h).sum := by
  simp only [BankD.groupsL, List.length_flatMap, BankD.length_chunksF]

/-! ### The bank -/

/-- **The cost of the counted bank** is at most `bankOps q d T R M h` operations of cost `w`,
when the numbers of the construction stay below `2^Z`. -/
theorem bankDC_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (T : ℤ)
    (hT0 : 0 ≤ T) (hTd : T ≤ d * q ^ 2) (R M h : ℕ)
    (hX : 4 * ((2 * q + 1) ^ d + R + M * h + 1) ^ 2 < 2 ^ Z) (hM : M < 2 ^ Z)
    (hh : h < 2 ^ Z) : (bankDC q d T R M h).cost ≤ BankD.bankOps q d T R M h * w := by
  have hqe := vecZ_exp hV
  set N := (2 * q + 1) ^ d with hN
  set X := N + R + M * h + 1 with hXdef
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have hX4 : X ^ 2 ≤ 4 * X ^ 2 := by omega
  have hNX : N ^ 2 < 2 ^ Z := lt_of_le_of_lt (Nat.pow_le_pow_left (show N ≤ X by omega) 2)
    (by omega)
  have hR : R < 2 ^ Z := by omega
  have hRZ : 4 * R ^ 2 + 2 < 2 ^ Z := by
    have : (R + 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hMh : M * h < 2 ^ Z := by omega
  have hTz : |T| < 2 ^ Z := by
    rw [abs_of_nonneg hT0]
    have : ((d * q ^ 2 : ℕ) : ℤ) < 2 ^ Z := by exact_mod_cast (show d * q ^ 2 < 2 ^ Z by omega)
    push_cast at this
    linarith
  have h4T : |4 * T| < 2 ^ Z := by
    rw [abs_of_nonneg (by positivity)]
    have : ((4 * (d * q ^ 2) : ℕ) : ℤ) < 2 ^ Z := by
      exact_mod_cast (show 4 * (d * q ^ 2) < 2 ^ Z by omega)
    push_cast at this
    linarith
  have h1 := ptsLC_cost_le hV hw T hTz R hNX hR
  set P := BankD.ptsL q d T R with hPdef
  have hPN : P.length ≤ N := BankD.length_ptsL_le q d T R
  have hPZ : P.length + 1 < 2 ^ Z := by
    have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    omega
  have hPc : InCube q d P := inCube_ptsL q d T R
  have hlen : (lenC P).cost ≤ P.length * cB Z := lenC_cost_le (by omega)
  have hc1 : cN P.length R ≤ cB Z := cN_le_cB (by omega) hR
  have hc2 : cN R R ≤ cB Z := cN_le_cB hR hR
  have hw1 : 1 ≤ w := by omega
  unfold bankDC BankD.bankOps
  simp only [cost_bind, ptsLC_val, lenC_val, eqN_cost, eqN_val]
  rw [← hPdef]
  by_cases hP : P.length = R
  · rw [if_pos hP]
    simp only [hP, decide_true, if_true, cost_bind]
    -- the colouring of the points
    have hg := gcolLC_cost_le (ballConfC T) (cc := 2 * BankD.vOp d) hw P
      (fun x hx y hy => le_trans (ballConfC_cost_le hV T h4T x y (hPc x hx) (hPc y hy))
        (Nat.mul_le_mul_left _ hw)) hPZ
    rw [gcolLC_val (BankD.ballConf T) (ballConfC T) (ballConfC_val T)]
    set A := BankD.gcolL (BankD.ballConf T) P with hAdef
    have hAl : A.length = R := by
      rw [hAdef, ← gcolLC_val (BankD.ballConf T) (ballConfC T) (ballConfC_val T),
        length_gcolLC, hP]
    have hAc : ∀ p ∈ A, ∀ i, |p.1 i| ≤ q := fun p hp i => by
      have : p.1 ∈ P := by
        rw [← BankD.map_fst_gcolL (BankD.ballConf T) P]
        exact List.mem_map.2 ⟨p, hp, rfl⟩
      exact hPc _ this i
    have hAs : ∀ p ∈ A, p.2 < 2 ^ Z := fun p hp => by
      rw [hAdef, ← gcolLC_val (BankD.ballConf T) (ballConfC T) (ballConfC_val T)] at hp
      have := gcolLC_snd_lt (ballConfC T) P p hp
      omega
    -- the refined classes
    have hr := refinedLC_cost_le hV hw R P hPc A hAl hAc hAs T hTz hRZ
    rw [refinedLC_val]
    set φ := fun a : Fin R => P.getD a.1 0 with hφ
    set rf := BankD.refinedL φ (BankD.colOf A) T with hrf
    have hsum : (rf.map List.length).sum = (BankD.edgesL φ T).length := by
      rw [hrf]; exact BankD.sum_length_refinedL
    have hCl : ∀ C ∈ rf, C.length < 2 ^ Z := fun C hC => by
      have : C.length ≤ (rf.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨C, hC, rfl⟩)
      have hE' := BankD.length_edgesL_le φ T
      have : R ^ 2 ≤ 4 * R ^ 2 := by omega
      omega
    have hG := length_groupsL_eq h φ (BankD.colOf A) T
    have hGs : (rf.map fun C => C.length / h).sum ≤ (rf.map List.length).sum :=
      List.sum_le_sum fun C _ => Nat.div_le_self _ _
    have hEl := BankD.length_edgesL_le φ T
    have hGZ : (rf.map fun C => C.length / h).sum < 2 ^ Z := by omega
    have hch := chunks_cost_le hw h hh rf hCl hGZ
    simp only [mapC_val, chunkCntC_val, sumNC_val, ltC_cost, ltC_val]
    rw [← hG] at hGZ ⊢
    set G := BankD.groupsL h φ (BankD.colOf A) T with hGdef
    have hlt : cN G.length M ≤ cB Z := cN_le_cB hGZ hM
    have e : (BankD.ptsOps q d T R + R + 2 + (BankD.gcolOps (2 * BankD.vOp d) P +
        BankD.edgesOps R d + BankD.groupByOps (BankD.keyOps R d) (BankD.vOp d + 2)
          (BankD.edgesL φ T).length + BankD.binSzFOps R +
        BankD.refinedOps R (BankD.classesL φ (BankD.colOf A) T) + BankD.chunkOps rf + G.length +
        2 + (if M ≤ G.length then M * h * (G.length + (BankD.edgesL φ T).length + 2) else 0))) *
        w = BankD.ptsOps q d T R * w + R * w + 2 * w + BankD.gcolOps (2 * BankD.vOp d) P * w +
        (BankD.binSzFOps R + BankD.edgesOps R d + BankD.groupByOps (BankD.keyOps R d)
          (BankD.vOp d + 2) (BankD.edgesL φ T).length +
          BankD.refinedOps R (BankD.classesL φ (BankD.colOf A) T)) * w +
        BankD.chunkOps rf * w + G.length * w + 2 * w +
        (if M ≤ G.length then M * h * (G.length + (BankD.edgesL φ T).length + 2) else 0) * w := by
      split_ifs <;> ring
    rw [e]
    have hlen' : (lenC P).cost ≤ R * w :=
      le_trans hlen (by rw [hP]; exact Nat.mul_le_mul_left _ (by omega))
    by_cases hMG : M ≤ G.length
    · rw [if_pos hMG]
      simp only [show ¬ G.length < M by omega, decide_false, Bool.false_eq_true, if_false,
        cost_bind, mulC_cost, mulC_val, cost_pure]
      have ht := takeC_cost_le (M * h) (flatMapC (chunkTabC h) rf).val
      have hmc : cN M h ≤ cB Z := cN_le_cB hM hh
      have hMh1 : M * h + 1 ≤ M * h * (G.length + (BankD.edgesL φ T).length + 2) * w + w := by
        have : M * h ≤ M * h * (G.length + (BankD.edgesL φ T).length + 2) := by
          rcases Nat.eq_zero_or_pos (M * h) with h0 | hpos
          · rw [h0]; simp
          · exact Nat.le_mul_of_pos_right _ (by omega)
        have : M * h * (G.length + (BankD.edgesL φ T).length + 2) ≤
            M * h * (G.length + (BankD.edgesL φ T).length + 2) * w := Nat.le_mul_of_pos_right _ hw1
        omega
      omega
    · rw [if_neg hMG]
      simp only [show G.length < M by omega, decide_true, if_true, cost_pure]
      omega
  · rw [if_neg hP]
    simp only [show decide (P.length = R) = false from decide_eq_false hP, Bool.false_eq_true,
      if_false, cost_pure]
    have e : (BankD.ptsOps q d T R + P.length + 2 + 0) * w =
        BankD.ptsOps q d T R * w + P.length * w + 2 * w := by ring
    rw [e]
    have : P.length * cB Z ≤ P.length * w := Nat.mul_le_mul_left _ (by omega)
    omega

/-! ### The search -/

lemma sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- **The operations of the search**, summed over the sizes, the dimensions and the
thresholds. -/
lemma searchOps_eq (q M h : ℕ) :
    BankD.searchOps q M h = ((List.range (BankD.ceilSqrt (M * h) + 1)).map fun i =>
      ((List.range (Nat.log 2 (M * h) + 1)).map fun j =>
        ((List.range ((j + 1) * q ^ 2 + 1)).map fun t : ℕ =>
          BankD.bankOps q (j + 1) (t : ℤ) (BankD.ceilSqrt (M * h) + i) M h + 1).sum).sum).sum := by
  unfold BankD.searchOps BankD.candL
  simp only [sum_map_flatMap, List.map_map, Function.comp_def]

lemma sum_const_le {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  rw [List.map_const', List.sum_const_nat]

lemma sum_map_le_mul_add {α : Type} (l : List α) (f g : α → ℕ) (w c : ℕ)
    (h : ∀ a ∈ l, f a ≤ g a * w + c) : (l.map f).sum ≤ (l.map g).sum * w + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have e : (g a + (l.map g).sum) * w + (l.length + 1) * c =
        (g a * w + c) + ((l.map g).sum * w + l.length * c) := by ring
    omega

lemma vecZ_mono {q d D Z : ℕ} (hV : vecZ q D Z) (hd : d ≤ D) : vecZ q d Z := by
  unfold vecZ at *
  have : 4 * (d + 1) * (q + 1) ^ 2 ≤ 4 * (D + 1) * (q + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  omega

/-- The thresholds of one dimension: their range and the banks tried. -/
lemma inner_cost_le {q d Z w : ℕ} (hV : vecZ q d Z) (hw : cB Z + 1 ≤ w) (R M h : ℕ)
    (hX : 4 * ((2 * q + 1) ^ d + R + M * h + 1) ^ 2 < 2 ^ Z) (hM : M < 2 ^ Z)
    (hh : h < 2 ^ Z) :
    (Gen.rangeC (d * (q * q) + 1)).cost +
        (findSomeC (fun t : ℕ => bankDC q d (t : ℤ) R M h) (List.range (d * (q * q) + 1))).cost ≤
      ((List.range (d * q ^ 2 + 1)).map fun t : ℕ =>
        BankD.bankOps q d (t : ℤ) R M h + 1).sum * w := by
  have hdq := vecZ_dq hV
  have e0 : d * (q * q) = d * q ^ 2 := by ring
  rw [e0]
  have h1 := findSomeC_cost_le (fun t : ℕ => bankDC q d (t : ℤ) R M h) (List.range (d * q ^ 2 + 1))
  have h2 : (Gen.rangeC (d * q ^ 2 + 1)).cost ≤ (d * q ^ 2 + 1) * cB Z :=
    rangeC_cost_le' (by omega)
  have h3 : ((List.range (d * q ^ 2 + 1)).map fun t : ℕ =>
      (bankDC q d (t : ℤ) R M h).cost + 1).sum ≤
      ((List.range (d * q ^ 2 + 1)).map fun t : ℕ => BankD.bankOps q d (t : ℤ) R M h * w + 1).sum :=
    List.sum_le_sum fun t ht => by
      rw [List.mem_range] at ht
      have := bankDC_cost_le hV hw (t : ℤ) (by positivity)
        (by exact_mod_cast (show t ≤ d * q ^ 2 by omega)) R M h hX hM hh
      omega
  have h4 : ((List.range (d * q ^ 2 + 1)).map fun t : ℕ =>
      BankD.bankOps q d (t : ℤ) R M h * w + 1).sum + (d * q ^ 2 + 1) * cB Z ≤
      ((List.range (d * q ^ 2 + 1)).map fun t : ℕ =>
        BankD.bankOps q d (t : ℤ) R M h + 1).sum * w := by
    rw [← List.sum_map_mul_right]
    have := List.sum_le_sum (l := List.range (d * q ^ 2 + 1))
      (f := fun t : ℕ => BankD.bankOps q d (t : ℤ) R M h * w + 1 + cB Z)
      (g := fun t : ℕ => (BankD.bankOps q d (t : ℤ) R M h + 1) * w) fun t _ => by
        have : (BankD.bankOps q d (t : ℤ) R M h + 1) * w =
            BankD.bankOps q d (t : ℤ) R M h * w + w := by ring
        omega
    rw [List.sum_map_add, sum_const_le, List.length_range] at this
    have e : (d * q ^ 2 + 1) * cB Z = (d * q ^ 2 + 1) * cB Z := rfl
    omega
  omega

lemma atRC_cost_le {q D Z w : ℕ} (hV : vecZ q D Z) (hw : cB Z + 1 ≤ w) (R M h : ℕ)
    (hX : 4 * ((2 * q + 1) ^ D + R + M * h + 1) ^ 2 < 2 ^ Z) (hM : M < 2 ^ Z) (hh : h < 2 ^ Z) :
    (atRC q D M h R).cost ≤ ((List.range D).map fun j =>
        ((List.range ((j + 1) * q ^ 2 + 1)).map fun t : ℕ =>
          BankD.bankOps q (j + 1) (t : ℤ) R M h + 1).sum).sum * w + D * (6 * w) := by
  have hqe := vecZ_exp hV
  have hD := vecZ_d hV
  simp only [atRC, cost_bind, rangeC_val']
  have h1 : (Gen.rangeC D).cost ≤ D * cB Z := rangeC_cost_le' (by omega)
  have h2 := findSomeC_cost_le (fun j => do
      let d ← addN j 1
      let q2 ← mulC q q
      let b ← mulC d q2
      let n ← addN b 1
      let ts ← Gen.rangeC n
      findSomeC (fun t : ℕ => bankDC q d (t : ℤ) R M h) ts) (List.range D)
  have h3 := sum_map_le_mul_add (List.range D) (fun j => (do
      let d ← addN j 1
      let q2 ← mulC q q
      let b ← mulC d q2
      let n ← addN b 1
      let ts ← Gen.rangeC n
      findSomeC (fun t : ℕ => bankDC q d (t : ℤ) R M h) ts : Cnt (Option (List (ℕ × ℕ)))).cost + 1)
    (fun j => ((List.range ((j + 1) * q ^ 2 + 1)).map fun t : ℕ =>
          BankD.bankOps q (j + 1) (t : ℤ) R M h + 1).sum) w (5 * w) (fun j hj => by
      rw [List.mem_range] at hj
      simp only [cost_bind, addN_cost, addN_val, mulC_cost, mulC_val, rangeC_val']
      have hVj : vecZ q (j + 1) Z := vecZ_mono hV (by omega)
      have hXj : 4 * ((2 * q + 1) ^ (j + 1) + R + M * h + 1) ^ 2 < 2 ^ Z := by
        have : (2 * q + 1) ^ (j + 1) ≤ (2 * q + 1) ^ D := Nat.pow_le_pow_right (by omega) (by omega)
        have : ((2 * q + 1) ^ (j + 1) + R + M * h + 1) ^ 2 ≤
            ((2 * q + 1) ^ D + R + M * h + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      have hi := inner_cost_le hVj hw R M h hXj hM hh
      have hdq := vecZ_dq hVj
      have c1 : cN j 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c2 : cN q q ≤ cB Z := cN_le_cB (by omega) (by omega)
      have c3 : cN (j + 1) (q * q) ≤ cB Z := cN_le_cB (by omega) (by rw [← sq]; omega)
      have c4 : cN ((j + 1) * (q * q)) 1 ≤ cB Z :=
        cN_le_cB (by rw [show (j + 1) * (q * q) = (j + 1) * q ^ 2 by ring]; omega) (by omega)
      omega)
  rw [List.length_range] at h3
  have h4 : D * cB Z ≤ D * w := Nat.mul_le_mul_left _ (by omega)
  have e : D * (6 * w) = D * (5 * w) + D * w := by ring
  omega

/-- **The cost of the counted search for the bank of Lemma 6.2**: at most `searchOps q M h`
operations of cost `w` for the candidates, and the loops over the sizes and dimensions. -/
theorem searchBankC_cost_le {q M h Z w : ℕ} (hw : cB Z + 1 ≤ w) (hM1 : 1 ≤ M) (hh1 : 1 ≤ h)
    (hV : vecZ q (Nat.log 2 (M * h) + 1) Z)
    (hX : 4 * ((2 * q + 1) ^ (Nat.log 2 (M * h) + 1) + 2 * BankD.ceilSqrt (M * h) + M * h + 1) ^ 2
      < 2 ^ Z) :
    (searchBankC q M h).cost ≤ BankD.searchOps q M h * w +
      (BankD.ceilSqrt (M * h) + 1) * (6 * (Nat.log 2 (M * h) + 1) + 3) * w +
        (M * h + Z + 6) * (3 * w) := by
  set n := M * h with hn
  set lo := BankD.ceilSqrt n with hlo
  set D := Nat.log 2 n + 1 with hD
  set X := (2 * q + 1) ^ D + 2 * lo + n + 1 with hXdef
  have hXX : X ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
  have hlo1 : lo ≤ n + 1 := BankD.ceilSqrt_le_succ n
  have hnZ : 4 * (n + 1) < 2 ^ Z := by omega
  have hM : M < 2 ^ Z := by have : M ≤ n := Nat.le_mul_of_pos_right _ hh1; omega
  have hh : h < 2 ^ Z := by have : h ≤ n := Nat.le_mul_of_pos_left _ hM1; omega
  have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  rw [searchOps_eq]
  simp only [searchBankC, cost_bind, mulC_cost, mulC_val, ceilSqrtC_val, logTwoC_val, addN_cost,
    addN_val, rangeC_val']
  rw [← hn, ← hlo, ← hD]
  have s1 : cN M h ≤ cB Z := cN_le_cB hM hh
  have s2 := ceilSqrtC_cost_le hnZ
  have s3 := logTwoC_cost_le (Z := Z) (n := n) (by omega) (by omega)
  have s4 : cN (Nat.log 2 n) 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have s5 : cN lo 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have s6 : (Gen.rangeC (lo + 1)).cost ≤ (lo + 1) * cB Z := rangeC_cost_le' (by omega)
  have h2 := findSomeC_cost_le (fun i => do
      let R ← addN lo i
      let r ← atRC q D M h R
      pure (r.map fun t => (R, t))) (List.range (lo + 1))
  have h3 := sum_map_le_mul_add (List.range (lo + 1)) (fun i => (do
      let R ← addN lo i
      let r ← atRC q D M h R
      pure (r.map fun t => (R, t)) : Cnt (Option (ℕ × List (ℕ × ℕ)))).cost + 1)
    (fun i => ((List.range D).map fun j =>
        ((List.range ((j + 1) * q ^ 2 + 1)).map fun t : ℕ =>
          BankD.bankOps q (j + 1) (t : ℤ) (lo + i) M h + 1).sum).sum) w (D * (6 * w) + 2 * w)
    (fun i hi => by
      rw [List.mem_range] at hi
      simp only [cost_bind, addN_cost, addN_val, cost_pure, Nat.add_zero]
      have hXi : 4 * ((2 * q + 1) ^ D + (lo + i) + M * h + 1) ^ 2 < 2 ^ Z := by
        have : ((2 * q + 1) ^ D + (lo + i) + M * h + 1) ^ 2 ≤ X ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega
      have ha := atRC_cost_le hV hw (lo + i) M h hXi hM hh
      have c1 : cN lo i ≤ cB Z := cN_le_cB (by omega) (by omega)
      omega)
  rw [List.length_range] at h3
  have e : (lo + 1) * (D * (6 * w) + 2 * w) + (lo + 1) * cB Z ≤
      (lo + 1) * (6 * D + 3) * w := by
    have : (lo + 1) * cB Z ≤ (lo + 1) * w := Nat.mul_le_mul_left _ (by omega)
    have e2 : (lo + 1) * (6 * D + 3) * w = (lo + 1) * (D * (6 * w) + 2 * w) + (lo + 1) * w := by
      ring
    omega
  have e3 : (n + 4) * (3 * cB Z) + Z * (3 * cB Z) + 3 * cB Z ≤ (n + Z + 6) * (3 * w) := by
    have : (n + Z + 6) * (3 * cB Z) ≤ (n + Z + 6) * (3 * w) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have e4 : (n + Z + 6) * (3 * cB Z) = (n + 4) * (3 * cB Z) + Z * (3 * cB Z) + 6 * cB Z := by
      ring
    omega
  omega

end Plan

end Gen

end Graded
