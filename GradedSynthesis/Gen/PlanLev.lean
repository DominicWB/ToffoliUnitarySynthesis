import GradedSynthesis.Gen.PlanBankCost
import GradedSynthesis.Gen.BankBenesD
import GradedSynthesis.Level.WBankDec

/-!
# Counted public data of one packed call (Lemma 6.2, Section 7.3)

The public data `Level.Pub.levData g h` of a packed call selecting one of `2^g` groups of `h`
phases is the bank of Lemma 6.2 with the router of its bins when the hypotheses of Lemma 6.2 hold
(`SharpHyp g h`), and the elementary bank with the router of residues otherwise. Here it is
computed by counted operations (Theorem 2.2); the constants `sc.q` (the lattice parameter of the
search) and `sharpK = ⌈max(Q₀, 0)²⌉` (the threshold of Lemma 6.2) are the absolute constants of
the algorithm, fixed once, and enter as given numbers.

* `sharpHypC K g h`: the integer test of `Level.Pub.sharpHyp_iff`
  (`0 < h`, `K ≤ 2^g h`, `2^g h · h^{1000} ≤ 2^{1000 g}`); `sharpHypC_iff`, `sharpHypC_val`:
  with `K = sharpK` it decides `SharpHyp g h`;
* `LevVal`: the computed data of a packed call: the bank side `R`, the bank as a table on ranks
  (entry `a h + t` is the pair of positions of tile `t` of group `a`), the number `k` of levels of
  the router and the table of the ranks of the neighbours (`rk (rt.nbr r l)`, which does not
  depend on the link `l`); `LevValSpec v d`: `v` is the data of `d`;
* `elemDataC`: the elementary data (`elemDataC_spec`); `levDataC`: the data of a packed call
  (**`levDataC_spec`**: with `sc.q` and `sharpK` they are those of `levData g h`);
* `mRC`, `nbrRC`: the counted families of the bank and of the router read by the generators
  (`mRC_val`, `nbrRC_val`, in the form of `Gen/BankBatch.lean`);
* cost bounds: `sharpHypC_cost_le`, `elemDataC_cost_le`, `levDataC_cost_le`.
-/

namespace Graded

namespace Gen

namespace Plan

open Exec Algo Graded.Bank

/-! ### The hypotheses of Lemma 6.2 -/

/-- The counted integer test `0 < h`, `K ≤ 2^g h` and `2^g h · h^E ≤ 2^{E g}`. -/
def sharpTestC (E K g h : ℕ) : Cnt Bool := do
  let c0 ← ltC 0 h
  let G ← pow2C g
  let Gh ← mulC G h
  let c1 ← ltC Gh K
  let hp ← powC h E
  let lhs ← mulC Gh hp
  let gE ← mulC E g
  let rhs ← pow2C gE
  let c2 ← ltC rhs lhs
  pure (c0 && !c1 && !c2)

/-- **The counted test of the hypotheses of Lemma 6.2** with the threshold `K`:
`0 < h`, `K ≤ 2^g h` and `2^g h · h^{1000} ≤ 2^{1000 g}` (`Level.Pub.sharpHyp_iff`). -/
def sharpHypC (K g h : ℕ) : Cnt Bool := sharpTestC 1000 K g h

lemma sharpTestC_val (E K g h : ℕ) : (sharpTestC E K g h).val = true ↔
    0 < h ∧ K ≤ 2 ^ g * h ∧ 2 ^ g * h * h ^ E ≤ 2 ^ (E * g) := by
  simp only [sharpTestC, val_bind, ltC_val, pow2C_val, mulC_val, powC_val, val_pure,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    and_assoc]

/-- **The counted test decides the hypotheses of Lemma 6.2** (with the threshold `sharpK`). -/
theorem sharpHypC_iff (g h : ℕ) :
    (sharpHypC Level.Pub.sharpK g h).val = true ↔ Level.Pub.SharpHyp g h := by
  rw [sharpHypC, sharpTestC_val, Level.Pub.sharpHyp_iff]

open Classical in
theorem sharpHypC_val (g h : ℕ) :
    (sharpHypC Level.Pub.sharpK g h).val = decide (Level.Pub.SharpHyp g h) := by
  by_cases hs : Level.Pub.SharpHyp g h
  · rw [decide_eq_true hs]; exact (sharpHypC_iff g h).2 hs
  · rw [decide_eq_false hs]
    exact Bool.eq_false_iff.2 fun h' => hs ((sharpHypC_iff g h).1 h')

lemma sharpTestC_cost_le {E K g h Z : ℕ} (hE : 1 ≤ E)
    (hZ : 2 ^ (E * g + 1) * (h + 1) ^ (E + 1) + K + E < 2 ^ Z) :
    (sharpTestC E K g h).cost ≤ ((E + 1) * g + E + 6) * cB Z := by
  set A := 2 ^ (E * g + 1) with hA
  set B := (h + 1) ^ (E + 1) with hB
  have hh1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hpos : 1 ≤ A := Nat.one_le_two_pow
  have hAB : A ≤ A * B := Nat.le_mul_of_pos_right _ hh1
  have hBA : B ≤ A * B := Nat.le_mul_of_pos_left _ hpos
  have hhp : h ^ E ≤ B := le_trans (Nat.pow_le_pow_left (Nat.le_succ h) E)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hh : h + 1 ≤ B := Nat.le_self_pow (by omega) _
  have hEg : 2 ^ (E * g) ≤ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgE : 2 ^ g ≤ 2 ^ (E * g) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hE)
  have hGh : 2 ^ g * h ≤ A * B := Nat.mul_le_mul (by omega) (by omega)
  have hGhE : 2 ^ g * h * h ^ E ≤ A * B := by
    have : h * h ^ E ≤ B := by
      rw [← pow_succ']; exact Nat.pow_le_pow_left (Nat.le_succ h) _
    calc 2 ^ g * h * h ^ E = 2 ^ g * (h * h ^ E) := by ring
      _ ≤ A * B := Nat.mul_le_mul (by omega) this
  have hg : g < 2 ^ Z := by have : g < 2 ^ g := Nat.lt_two_pow_self; omega
  have hEgZ : E * g < 2 ^ Z := by have : E * g < 2 ^ (E * g) := Nat.lt_two_pow_self; omega
  simp only [sharpTestC, cost_bind, ltC_cost, pow2C_val, mulC_cost, mulC_val, powC_val,
    cost_pure]
  have c0 : cN 0 h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c1 := pow2C_cost_le' (Z := Z) g (by omega)
  have c2 : cN (2 ^ g) h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 : cN (2 ^ g * h) K ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c4 := powC_cost_le (Z := Z) h (by omega) (by omega) E (by omega)
  have c5 : cN (2 ^ g * h) (h ^ E) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c6 : cN E g ≤ cB Z := cN_le_cB (by omega) hg
  have c7 := pow2C_cost_le' (Z := Z) (E * g) (by omega)
  have c8 : cN (2 ^ (E * g)) (2 ^ g * h * h ^ E) ≤ cB Z := cN_le_cB (by omega) (by omega)
  have e : ((E + 1) * g + E + 6) * cB Z =
      g * cB Z + E * cB Z + E * g * cB Z + 6 * cB Z := by ring
  rw [e]
  omega

/-- The cost of the counted test of the hypotheses of Lemma 6.2. -/
lemma sharpHypC_cost_le {K g h Z : ℕ}
    (hZ : 2 ^ (1000 * g + 1) * (h + 1) ^ (1000 + 1) + K + 1000 < 2 ^ Z) :
    (sharpHypC K g h).cost ≤ ((1000 + 1) * g + 1000 + 6) * cB Z :=
  sharpTestC_cost_le (by norm_num) hZ

/-! ### The computed data of a packed call -/

/-- **The computed data of one packed call**: the bank side, the bank as a table on ranks (entry
`a h + t` is the pair of positions of tile `t` of group `a`), the number of levels of the router
and the ranks of the neighbours of the positions. -/
structure LevVal where
  /-- The number of positions on each side of the bank. -/
  R : ℕ
  /-- The bank on ranks. -/
  tab : List (ℕ × ℕ)
  /-- The number of levels of the router. -/
  k : ℕ
  /-- The ranks of the neighbours of the positions. -/
  nbr : List ℕ

/-- **The computed data are those of the public data `d`.** -/
structure LevValSpec {g h : ℕ} (v : LevVal) (d : Level.Pub.LevelData g h) : Prop where
  R_eq : v.R = d.R
  tab_eq : v.tab = bankTab d.m
  k_eq : v.k = d.rt.k
  nbr_eq : ∀ (r : Fin d.R) (l : Fin 3), v.nbr.getD r 0 = (Rk.rk (d.rt.nbr r l) : ℕ)

/-- **The counted bank of a packed call**: the pair of positions of tile `t` of group `a`, read
in the table. -/
def mRC (tab : List (ℕ × ℕ)) (h a t : ℕ) : Cnt (ℕ × ℕ) := do
  let i ← mulC a h
  let j ← addN i t
  Gen.Bank.nthC (0, 0) tab j

/-- **The counted neighbours of the router**: the rank of `rt.nbr r l`, read in the table. -/
def nbrRC (nbr : List ℕ) (r _l : ℕ) : Cnt ℕ := Gen.Bank.nthC 0 nbr r

theorem mRC_val {g h : ℕ} {v : LevVal} {d : Level.Pub.LevelData g h} (hv : LevValSpec v d)
    (a : Fin (2 ^ g)) (t : Fin h) :
    (mRC v.tab h a t).val = (((d.m a t).1 : ℕ), ((d.m a t).2 : ℕ)) := by
  simp only [mRC, val_bind, mulC_val, addN_val, Gen.Bank.nthC_val, hv.tab_eq]
  exact getD_bankTab d.m a t

theorem nbrRC_val {g h : ℕ} {v : LevVal} {d : Level.Pub.LevelData g h} (hv : LevValSpec v d)
    (r : Fin d.R) (l : Fin 3) : (nbrRC v.nbr r l).val = (Rk.rk (d.rt.nbr r l) : ℕ) := by
  simp only [nbrRC, Gen.Bank.nthC_val]
  exact hv.nbr_eq r l

lemma mRC_cost_le {Z : ℕ} (tab : List (ℕ × ℕ)) (h a t : ℕ) (hZ : a * h + t < 2 ^ Z)
    (ha : a < 2 ^ Z) (hh : h < 2 ^ Z) : (mRC tab h a t).cost ≤ 2 * cB Z + (a * h + t + 1) := by
  simp only [mRC, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
  have c1 := cN_le_cB ha hh
  have c2 := cN_le_cB (show a * h < 2 ^ Z by omega) (show t < 2 ^ Z by omega)
  have c3 := Gen.Bank.nthC_cost_le (0, 0) tab (a * h + t)
  omega

lemma nbrRC_cost_le (nbr : List ℕ) (r l : ℕ) : (nbrRC nbr r l).cost ≤ r + 1 :=
  Gen.Bank.nthC_cost_le 0 nbr r

/-! ### The elementary data -/

/-- **The counted table of the elementary bank** (`Level.Pub.elemBank`): group `x` joins
position `t` of its left bin `x / B` to position `t` of its right bin `x mod B`, `B = 2^{⌈g/2⌉}`;
the positions are `t + h · bin`. -/
def elemTabC (g h : ℕ) : Cnt (List (ℕ × ℕ)) := do
  let e1 ← addN g 1
  let be ← divC e1 2
  let B ← pow2C be
  let M ← pow2C g
  let xs ← Gen.rangeC M
  flatMapC (fun x => do
    let a ← divC x B
    let b ← modC x B
    let ha ← mulC h a
    let hb ← mulC h b
    let ts ← Gen.rangeC h
    mapC (fun t => do
      let u ← addN t ha
      let v ← addN t hb
      pure (u, v)) ts) xs

/-- **The counted elementary data** (`Level.Pub.elemData`): the bank side `2^{⌈g/2⌉} h`, the
elementary bank, and the router of residues (`k = ⌈log₂ h⌉`, the neighbour of `p` is
`p mod h`). -/
def elemDataC (g h : ℕ) : Cnt LevVal := do
  let e1 ← addN g 1
  let be ← divC e1 2
  let B ← pow2C be
  let R ← mulC B h
  let tab ← elemTabC g h
  let k ← clogTwoC h
  let K ← pow2C k
  let ps ← Gen.rangeC R
  let nb ← mapC (fun p => do
    let r ← modC p h
    modC r K) ps
  pure ⟨R, tab, k, nb⟩

lemma pr_elemBank (g h : ℕ) (x : Fin (2 ^ g)) (t : Fin h) :
    pr (Level.Pub.elemBank g h x t) =
      (t + h * (x / 2 ^ Level.Pub.binE g), t + h * (x % 2 ^ Level.Pub.binE g)) := by
  simp only [pr, Level.Pub.elemBank, finProdFinEquiv_apply_val, Level.Pub.binOf,
    finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, Fin.val_castLE]

lemma elemTabC_val (g h : ℕ) : (elemTabC g h).val = bankTab (Level.Pub.elemData g h).m := by
  simp only [elemTabC, val_bind, addN_val, divC_val, pow2C_val, rangeC_val', flatMapC_val,
    modC_val, mulC_val, mapC_val, val_pure]
  unfold bankTab
  show _ = (List.finRange (2 ^ g)).flatMap fun a =>
    (List.finRange h).map fun t => pr (Level.Pub.elemBank g h a t)
  simp only [pr_elemBank]
  rw [← Gen.Bank.map_val_finRange (2 ^ g), List.flatMap_map, ← Gen.Bank.map_val_finRange h]
  simp only [List.map_map, Function.comp_def]
  rfl

theorem elemDataC_spec (g h : ℕ) : LevValSpec (elemDataC g h).val (Level.Pub.elemData g h) where
  R_eq := by
    simp only [elemDataC, val_bind, addN_val, divC_val, pow2C_val, mulC_val, val_pure,
      Level.Pub.elemData_R, Level.Pub.binE]
  tab_eq := by
    simp only [elemDataC, val_bind, addN_val, divC_val, pow2C_val, mulC_val, val_pure]
    exact elemTabC_val g h
  k_eq := by
    simp only [elemDataC, val_bind, val_pure, clogTwoC_val]
    rfl
  nbr_eq r l := by
    simp only [elemDataC, val_bind, addN_val, divC_val, pow2C_val, mulC_val, val_pure,
      clogTwoC_val, rangeC_val', mapC_val, modC_val]
    have hr : (r : ℕ) < 2 ^ ((g + 1) / 2) * h := r.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    simp only [Option.map_some, Option.getD_some]
    show _ = ((Rk.rk ((posIdx (BankD.kMod h)).symm ⟨r % h % 2 ^ BankD.kMod h,
      Nat.mod_lt _ (by positivity)⟩) : Fin _) : ℕ)
    rw [Graded.Gen.Bank.rk_posIdx_symm]
    rfl

/-! ### The data of a packed call -/

/-- **The counted router of the bins** of a bank on `R` positions (`BankD.binRouter`): the number
of levels `kB R` and the neighbour ranks, the bins `p / binSz R`. -/
def binRtC (R : ℕ) : Cnt (ℕ × List ℕ) := do
  let k ← kBFromC R R 0 1
  let sz ← binSzFC R
  let ps ← Gen.rangeC R
  let nb ← mapC (fun p => divC p sz) ps
  pure (k, nb)

/-- **The counted data of a packed call** (`Level.Pub.levData`) with the lattice parameter `q₀`
and the threshold `K₀` of Lemma 6.2: the test of the hypotheses; if they hold, the bank found by
the search and the router of its bins; otherwise the elementary data. -/
def levDataC (q₀ K₀ g h : ℕ) : Cnt LevVal := do
  let s ← sharpHypC K₀ g h
  if s then do
    let M ← pow2C g
    let r ← searchBankC q₀ M h
    match r with
    | some x => do
      let rt ← binRtC x.1
      pure ⟨x.1, x.2, rt.1, rt.2⟩
    | none => pure ⟨0, [], 0, []⟩
  else elemDataC g h

lemma binRtC_val (R : ℕ) :
    (binRtC R).val = (BankD.kB R, (List.range R).map fun p => p / BankD.binSz R) := by
  simp only [binRtC, val_bind, kBFromC_val, binSzFC_val, rangeC_val', mapC_val, divC_val,
    val_pure]
  rw [show BankD.kBFrom R R 0 1 = BankD.kBScan R from rfl, BankD.kBScan_eq]

/-- **The counted data are the public data of the packed call** (Section 7.3), with the
constants `sc.q` and `sharpK` of Lemma 6.2. -/
theorem levDataC_spec (g h : ℕ) :
    LevValSpec (levDataC Level.Pub.sc.q Level.Pub.sharpK g h).val (Level.Pub.levData g h) := by
  by_cases hs : Level.Pub.SharpHyp g h
  · have e : Level.Pub.levData g h = Level.Pub.sharpData hs := dif_pos hs
    rw [e]
    have hc : (sharpHypC Level.Pub.sharpK g h).val = true := (sharpHypC_iff g h).2 hs
    have hsv : (searchBankC Level.Pub.sc.q (2 ^ g) h).val =
        some ((Level.Pub.sharpBank hs).1, bankTab (Level.Pub.sharpBank hs).2) := by
      rw [searchBankC_val, Level.Pub.sharpBank_eq hs]; rfl
    simp only [levDataC, val_bind, hc, if_true, pow2C_val, hsv, binRtC_val, val_pure]
    refine ⟨rfl, rfl, rfl, fun r l => ?_⟩
    have hr : (r : ℕ) < (Level.Pub.sharpBank hs).1 := r.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    simp only [Option.map_some, Option.getD_some]
    show _ = ((Rk.rk (BankD.binCode r) : Fin _) : ℕ)
    rw [BankD.binCode, Graded.Gen.Bank.rk_posIdx_symm]
    rfl
  · have e : Level.Pub.levData g h = Level.Pub.elemData g h := dif_neg hs
    rw [e]
    have hc : (sharpHypC Level.Pub.sharpK g h).val = false :=
      Bool.eq_false_iff.2 fun h' => hs ((sharpHypC_iff g h).1 h')
    simp only [levDataC, val_bind, hc, Bool.false_eq_true, if_false]
    exact elemDataC_spec g h

/-! ### Costs -/

lemma binRtC_cost_le {Z w : ℕ} (hw : cB Z + 1 ≤ w) (R : ℕ) (hZ : 4 * R + 2 < 2 ^ Z) :
    (binRtC R).cost ≤ (12 * R + 9) * w := by
  have h1 := kBFromC_cost_le R hZ R 0 (by simp)
  simp only [pow_zero] at h1
  have h2 := binSzFC_cost_le hw R hZ
  simp only [binRtC, cost_bind, binSzFC_val, rangeC_val', cost_pure]
  have h3 : (Gen.rangeC R).cost ≤ R * cB Z := rangeC_cost_le' (by omega)
  have hs : BankD.binSz R < 2 ^ Z := lt_of_le_of_lt (binSz_le_self R) (by omega)
  have h4 := mapC_cost_le (fun p => divC p (BankD.binSz R)) (List.range R) (B := cB Z)
    fun p hp => by
      rw [List.mem_range] at hp
      exact cN_le_cB (by omega) hs
  rw [List.length_range] at h4
  unfold BankD.binSzFOps at h2
  have e1 : R * (4 * cB Z) ≤ 4 * R * w := by nlinarith
  have e2 : R * cB Z ≤ R * w := Nat.mul_le_mul_left _ (by omega)
  have e3 : R * (cB Z + 1) ≤ R * w := Nat.mul_le_mul_left _ hw
  have e : (12 * R + 9) * w = 4 * R * w + (6 * R + 9) * w + R * w + R * w := by ring
  rw [e]
  omega

lemma elemTabC_cost_le {Z w : ℕ} (hw : cB Z + 1 ≤ w) (g h : ℕ)
    (hZ : 2 ^ g * (h + 1) + 2 * h + g + 2 < 2 ^ Z) :
    (elemTabC g h).cost ≤ (2 ^ g * (3 * h + 6) + 3 * g + 4) * w := by
  set B := 2 ^ ((g + 1) / 2) with hB
  have hBg : B ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBpos : 0 < B := by positivity
  have hg1 : g + 1 < 2 ^ Z := by omega
  have hgg : 2 ^ g ≤ 2 ^ g * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hgh : 2 ^ g * h ≤ 2 ^ g * (h + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [elemTabC, cost_bind, addN_cost, addN_val, divC_cost, divC_val, pow2C_val,
    rangeC_val']
  rw [← hB]
  have c1 : cN g 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN (g + 1) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 := pow2C_cost_le' (Z := Z) ((g + 1) / 2) (by rw [← hB]; omega)
  have c4 := pow2C_cost_le' (Z := Z) g (by omega)
  have c5 : (Gen.rangeC (2 ^ g)).cost ≤ 2 ^ g * cB Z := rangeC_cost_le' (by omega)
  have c6 := flatMapC_cost_le (fun x => do
      let a ← divC x B
      let b ← modC x B
      let ha ← mulC h a
      let hb ← mulC h b
      let ts ← Gen.rangeC h
      mapC (fun t => do
        let u ← addN t ha
        let v ← addN t hb
        pure (u, v)) ts) (List.range (2 ^ g)) (B := (3 * h + 5) * w) (fun x hx => by
    rw [List.mem_range] at hx
    simp only [cost_bind, val_bind, divC_cost, divC_val, modC_cost, modC_val, mulC_cost,
      mulC_val, rangeC_val', mapC_val, List.length_map, List.length_range]
    have hxB : x / B ≤ x := Nat.div_le_self _ _
    have hxm : x % B < B := Nat.mod_lt _ hBpos
    have hhx : h * (x / B) + h < 2 ^ g * (h + 1) := by
      have : x / B < 2 ^ g := lt_of_le_of_lt hxB hx
      nlinarith
    have hhm : h * (x % B) + h < 2 ^ g * (h + 1) := by nlinarith
    have d1 : cN x B ≤ cB Z := cN_le_cB (by omega) (by omega)
    have d3 : cN h (x / B) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have d4 : cN h (x % B) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have d5 : (Gen.rangeC h).cost ≤ h * cB Z := rangeC_cost_le' (by omega)
    have d6 := mapC_cost_le (fun t => do
        let u ← addN t (h * (x / B))
        let v ← addN t (h * (x % B))
        pure (u, v)) (List.range h) (B := 2 * cB Z) (fun t ht => by
      rw [List.mem_range] at ht
      simp only [cost_bind, addN_cost, cost_pure]
      have := cN_le_cB (show t < 2 ^ Z by omega) (show h * (x / B) < 2 ^ Z by omega)
      have := cN_le_cB (show t < 2 ^ Z by omega) (show h * (x % B) < 2 ^ Z by omega)
      omega)
    rw [List.length_range] at d6
    have E1 : h * cB Z + h * (2 * cB Z + 1) + h ≤ 3 * h * w := by
      have := Nat.mul_le_mul_left (3 * h) hw
      have e' : 3 * h * (cB Z + 1) = h * cB Z + h * (2 * cB Z + 1) + 2 * h := by ring
      omega
    have e : (3 * h + 5) * w = 3 * h * w + 5 * w := by ring
    rw [e]
    omega)
  rw [List.length_range] at c6
  have F1 : (g + 1) / 2 * cB Z + g * cB Z + 2 * cB Z ≤ 3 * g * w + 4 * w := by
    have a1 : (g + 1) / 2 ≤ g + 1 := Nat.div_le_self _ _
    have a2 := Nat.mul_le_mul_right (cB Z) a1
    have a3 := Nat.mul_le_mul_left (2 * g + 3) hw
    nlinarith
  have F2 : 2 ^ g * cB Z ≤ 2 ^ g * w := Nat.mul_le_mul_left _ (by omega)
  have e3 : (2 ^ g * (3 * h + 6) + 3 * g + 4) * w =
      2 ^ g * ((3 * h + 5) * w) + 2 ^ g * w + 3 * g * w + 4 * w := by ring
  rw [e3]
  omega

lemma elemDataC_cost_le {Z w : ℕ} (hw : cB Z + 1 ≤ w) (g h : ℕ)
    (hZ : 2 ^ g * (h + 1) + 2 * h + g + 2 < 2 ^ Z) :
    (elemDataC g h).cost ≤ (2 ^ g * (3 * h + 6) + 4 * (2 ^ g * h) + 6 * h + 4 * g + 12) * w := by
  set B := 2 ^ ((g + 1) / 2) with hB
  have hBg : B ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgg : 2 ^ g ≤ 2 ^ g * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hgh : 2 ^ g * h ≤ 2 ^ g * (h + 1) := Nat.mul_le_mul_left _ (by omega)
  have hBh : B * h ≤ 2 ^ g * h := Nat.mul_le_mul_right _ hBg
  have hT := elemTabC_cost_le hw g h hZ
  simp only [elemDataC, cost_bind, addN_cost, addN_val, divC_cost, divC_val, pow2C_val,
    mulC_cost, mulC_val, clogTwoC_val, rangeC_val', cost_pure]
  rw [← hB]
  have c1 : cN g 1 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c2 : cN (g + 1) 2 ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c3 := pow2C_cost_le' (Z := Z) ((g + 1) / 2) (by rw [← hB]; omega)
  have c4 : cN B h ≤ cB Z := cN_le_cB (by omega) (by omega)
  have c5 := clogTwoC_cost_le (Z := Z) (n := h) (by omega)
  have hk : Nat.clog 2 h ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | hp
    · subst h0; simp
    · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 Nat.lt_two_pow_self.le
  have hK : 2 ^ Nat.clog 2 h ≤ 2 * h + 1 := by
    rcases Nat.lt_or_ge h 2 with h2 | h2
    · interval_cases h <;> simp
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h2
      simp only [Nat.pred_eq_sub_one] at this
      have hpos : 0 < Nat.clog 2 h := Nat.clog_pos (by norm_num) h2
      have e : 2 ^ Nat.clog 2 h = 2 * 2 ^ (Nat.clog 2 h - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have c6 := pow2C_cost_le' (Z := Z) (Nat.clog 2 h) (by omega)
  have c7 : (Gen.rangeC (B * h)).cost ≤ B * h * cB Z := rangeC_cost_le' (by omega)
  have c8 := mapC_cost_le (fun p => do
      let r ← modC p h
      modC r (2 ^ Nat.clog 2 h)) (List.range (B * h)) (B := 2 * cB Z) (fun p hp => by
    rw [List.mem_range] at hp
    simp only [cost_bind, modC_cost, modC_val]
    have := cN_le_cB (show p < 2 ^ Z by omega) (show h < 2 ^ Z by omega)
    have := cN_le_cB (show p % h < 2 ^ Z by
      have := Nat.mod_le p h; omega) (show 2 ^ Nat.clog 2 h < 2 ^ Z by omega)
    omega)
  rw [List.length_range] at c8
  have e1 : (g + 1) / 2 * cB Z ≤ g * w + w := by
    have a1 : (g + 1) / 2 ≤ g + 1 := Nat.div_le_self _ _
    have a2 := Nat.mul_le_mul_right (cB Z) a1
    have a3 := Nat.mul_le_mul_left (g + 1) hw
    nlinarith
  have e2 : h * (3 * cB Z) ≤ 3 * h * w := by
    have := Nat.mul_le_mul_left (3 * h) hw; nlinarith
  have e3 : Nat.clog 2 h * cB Z ≤ h * w := Nat.mul_le_mul hk (by omega)
  have e4 : B * h * cB Z ≤ 2 ^ g * h * w := Nat.mul_le_mul hBh (by omega)
  have e5 : B * h * (2 * cB Z + 1) ≤ 2 * (2 ^ g * h) * w + 2 ^ g * h * w := by
    have a1 := Nat.mul_le_mul hBh (show 2 * cB Z + 1 ≤ 3 * w by omega)
    have e' : 2 ^ g * h * (3 * w) = 2 * (2 ^ g * h) * w + 2 ^ g * h * w := by ring
    omega
  have e : (2 ^ g * (3 * h + 6) + 4 * (2 ^ g * h) + 6 * h + 4 * g + 12) * w =
      (2 ^ g * (3 * h + 6) + 3 * g + 4) * w + 2 ^ g * h * w + (2 * (2 ^ g * h) * w +
        2 ^ g * h * w) + 3 * h * w + h * w + 2 * h * w + g * w + 8 * w := by ring
  rw [e]
  omega

/-- The cost of the search for the bank of a packed call with `2^g` groups of `h` phases. -/
def searchCost (q₀ g h Z w : ℕ) : ℕ :=
  BankD.searchOps q₀ (2 ^ g) h * w +
    (BankD.ceilSqrt (2 ^ g * h) + 1) * (6 * (Nat.log 2 (2 ^ g * h) + 1) + 3) * w +
    (2 ^ g * h + Z + 6) * (3 * w)

/-- **The cost of the counted data of a packed call**: the test of the hypotheses of Lemma 6.2,
the search and the router of the bins, or the elementary data. The size parameter `Z` bounds
the numbers of the test (`hS`), of the elementary data (`hE`) and of the search (`hV`, `hX`). -/
theorem levDataC_cost_le {q₀ K₀ g h Z w : ℕ} (hw : cB Z + 1 ≤ w) (hh1 : 1 ≤ h)
    (hS : 2 ^ (1000 * g + 1) * (h + 1) ^ (1000 + 1) + K₀ + 1000 < 2 ^ Z)
    (hE : 2 ^ g * (h + 1) + 2 * h + g + 2 < 2 ^ Z)
    (hV : vecZ q₀ (Nat.log 2 (2 ^ g * h) + 1) Z)
    (hX : 4 * ((2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * h) + 1) + 2 * BankD.ceilSqrt (2 ^ g * h) +
      2 ^ g * h + 1) ^ 2 < 2 ^ Z) :
    (levDataC q₀ K₀ g h).cost ≤ ((1000 + 1) * g + 1000 + 6) * cB Z + g * cB Z +
      searchCost q₀ g h Z w + (24 * BankD.ceilSqrt (2 ^ g * h) + 9) * w +
      (2 ^ g * (3 * h + 6) + 4 * (2 ^ g * h) + 6 * h + 4 * g + 12) * w := by
  have h1 := sharpHypC_cost_le hS
  have h5 := elemDataC_cost_le hw g h hE
  have hgg : 2 ^ g ≤ 2 ^ g * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold levDataC
  simp only [cost_bind]
  split
  · simp only [cost_bind, pow2C_val]
    have h2 := pow2C_cost_le' (Z := Z) g (by omega)
    have h3 := searchBankC_cost_le hw Nat.one_le_two_pow hh1 hV hX
    unfold searchCost
    split
    · rename_i x hx
      rw [searchBankC_val] at hx
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      have hR := (BankD.searchBank_spec hy).2.2.2
      have hX1 : 1 ≤ 2 ^ g * h := Nat.mul_le_mul Nat.one_le_two_pow hh1
      set X := (2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * h) + 1) + 2 * BankD.ceilSqrt (2 ^ g * h) +
        2 ^ g * h + 1 with hXdef
      have hX3 : 2 ≤ X := by
        have : 1 ≤ (2 * q₀ + 1) ^ (Nat.log 2 (2 ^ g * h) + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hX2 : 4 * X + 2 ≤ 4 * X ^ 2 := by nlinarith
      have h4 := binRtC_cost_le hw y.1 (by omega)
      simp only [cost_bind, cost_pure]
      have e : (12 * y.1 + 9) * w ≤ (24 * BankD.ceilSqrt (2 ^ g * h) + 9) * w :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [cost_pure]
      omega
  · omega

end Plan

end Gen

end Graded
