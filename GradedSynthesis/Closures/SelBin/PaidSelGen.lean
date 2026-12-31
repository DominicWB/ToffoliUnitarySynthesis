import GradedSynthesis.Closures.SelBin.PaidController
import GradedSynthesis.Algo.ChainX
import GradedSynthesis.Closures.SelBin.PaidLayout
import GradedSynthesis.Closures.SelBin.PaidSupplied

/-!
Selection from finite data. The mode input is a flat list in label, setting rank,
bit order. The program input is a list of the package's finite tree records,
passed by reference. Only the semantic specification extends it to a function.
-/

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

namespace Graded.Algo.X.Paid

open Exec Gen Gen.BinSel Upper Round Depth Sec5

abbrev Program (N : ℕ) := KW.Desc (Fin (qOf N))

/-- The interpretation of a literal table. -/
noncomputable def modes (k m : ℕ) (t : List Bool) :
    Fin m → Bits (Fin k) → Bits (Fin 2) :=
  fun i a j => (modeListR (2 ^ k) t i (Rk.rk a) j).val

theorem modes_encode {k m : ℕ} (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    modes k m (modeList μ) = μ := by
  funext i a j
  exact modeListR_val μ i i.isLt a j

theorem encode_modes {k m : ℕ} (t : List Bool) (ht : t.length = m * 2 ^ k * 2) :
    modeList (modes k m t) = t := by
  unfold modeList
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, ht]
  intro i _ hi
  have hi' := hi
  rw [ht] at hi'
  have h : i / 2 / 2 ^ k < m := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2
    ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).2 hi')
  simp only [List.getElem_map, List.getElem_range, modeAt, dif_pos h]
  simp only [modes, modeListR, val_bind, mulC_val, addN_val, Bank.nthC_val, Rk.rk_unrk]
  have h1 : i / 2 / 2 ^ k * 2 ^ k + i / 2 % 2 ^ k = i / 2 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [h1, show i / 2 * 2 + i % 2 = i by omega, List.getD_eq_getElem _ _ hi]

/-- Copy the supplied bits, one read and one map cell each. No oracle for μ. -/
def copyBits (t : List Bool) : Cnt (List Bool) := mapC (fun b => ⟨b, 1⟩) t

theorem copyBits_val (t : List Bool) : (copyBits t).val = t := by
  simp [copyBits]

theorem copyBits_cost (t : List Bool) : (copyBits t).cost = 2 * t.length := by
  unfold copyBits
  induction t with
  | nil => rfl
  | cons b t ih =>
    simp only [mapC, cost_bind, cost_tick, cost_pure, List.length_cons]
    omega

/-- Exchange adjacent positions, test the label, then traverse to that position
or to slot zero for padding. -/
def readProgram {α : Type} (d : α) (xs : List α) (m j : ℕ) : Cnt α := do
  let i ← GX.progIdxR j
  let valid ← ltC i m
  Bank.nthC d xs (if valid then i else 0)

theorem readProgram_val {α : Type} (d : α) (xs : List α) (m j : ℕ) :
    (readProgram d xs m j).val = binIn m (fun i => xs.getD i d) j := by
  simp only [readProgram, val_bind, GX.progIdxR_val, ltC_val, decide_eq_true_eq,
    Bank.nthC_val, binIn, padN, pidx]
  split <;> rfl

theorem readProgram_cost {α : Type} (d : α) (xs : List α) {m j W : ℕ}
    (hm : m + 2 ≤ W) (hj : j + 2 ≤ W) :
    (readProgram d xs m j).cost ≤ 6 * cB W + W := by
  have hw : W < 2 ^ W := Nat.lt_two_pow_self
  have hp : (GX.progIdxR j).val ≤ j + 1 := by rw [GX.progIdxR_val]; omega
  have h1 := GX.progIdxR_cost_le (show j + 2 < 2 ^ W by omega)
  have h2 := cN_le_cB (show (GX.progIdxR j).val < 2 ^ W by omega) (show m < 2 ^ W by omega)
  have h3 := Bank.nthC_cost_le d xs (if (ltC (GX.progIdxR j).val m).val then
    (GX.progIdxR j).val else 0)
  simp only [readProgram, cost_bind, ltC_cost]
  split_ifs at * <;> omega

/-- Add the cost of the finite reader to each annotation, keeping its actual
data-dependent annotation cost on the right. -/
lemma map_overhead {α β : Type} (f g : α → Cnt β) {b : ℕ} :
    ∀ xs : List α, (∀ x ∈ xs, (f x).cost ≤ (g x).cost + b) →
      (mapC f xs).cost ≤ (mapC g xs).cost + xs.length * b
  | [], _ => by simp [mapC]
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := map_overhead f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [mapC, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.succ_mul]
    omega

/-- The total extension occurs in the specification only. -/
def asOut (N : ℕ) (xs : List (Program N)) (d : Program N) : Out N := fun i => xs.getD i d

theorem asOut_get (N : ℕ) (xs : List (Program N)) (d : Program N) (i : Fin xs.length) :
    asOut N xs d i = xs[i.val] := List.getD_eq_getElem _ _ i.isLt

noncomputable def annOne (R : Dsc.PlanR) (N m : ℕ) (d : Program N)
    (xs : List (Program N)) (j : ℕ) : Cnt (GX.ATrN N) := do
  let x ← readProgram d xs m j
  Dsc.annC (walshFam (lN N)) R (kk (lN N) + 1) x

lemma cnt_eq {α : Type} {a b : Cnt α} (h : a.val = b.val) (hc : a.cost = b.cost) :
    a = b := by
  cases a
  cases b
  congr

theorem annOne_eq (R : Dsc.PlanR) (N m : ℕ) (d : Program N)
    (xs : List (Program N)) (j : ℕ) :
    annOne R N m d xs j = (do
      tick (readProgram d xs m j).cost
      GX.annX R N (binIn m (asOut N xs d)) j) := by
  apply cnt_eq <;> simp only [annOne, val_bind, cost_bind, cost_tick, readProgram_val] <;> rfl

noncomputable def annotate (R : Dsc.PlanR) (N l m : ℕ) (d : Program N)
    (xs : List (Program N)) : Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a ← annOne R N m d xs 0
  let L ← addN l 1
  let n ← pow2C L
  let js ← Gen.rangeC n
  let bs ← mapC (annOne R N m d xs) js
  pure (a, bs)

theorem annotate_val (R : Dsc.PlanR) (N l m : ℕ) (d : Program N) (xs : List (Program N)) :
    (annotate R N l m d xs).val = (annLB R N l (binIn m (asOut N xs d))).val := by
  simp only [annotate, val_bind, addN_val, pow2C_val, Gen.rangeC_val',
    mapC_val, annOne_eq, val_pure, annLB_val]

def extraAnn (W : ℕ) := cB W + W * cB W + (W + 1) * (6 * cB W + W)

theorem annotate_cost (R : Dsc.PlanR) (N l m : ℕ) (d : Program N) (xs : List (Program N))
    {W : ℕ} (hm : m + 2 ≤ W) (hl : l + 2 ≤ W) (ht : 2 ^ (l + 1) + 2 ≤ W) :
    (annotate R N l m d xs).cost ≤
      (annLB R N l (binIn m (asOut N xs d))).cost + extraAnn W := by
  have hw : W < 2 ^ W := Nat.lt_two_pow_self
  have hc := cN_le_cB (show l < 2 ^ W by omega) (show 1 < 2 ^ W by omega)
  have hr := (Gen.rangeC_cost_le' (show 2 ^ (l + 1) < 2 ^ W by omega)).trans
    (Nat.mul_le_mul_right (cB W) (show 2 ^ (l + 1) ≤ W by omega))
  have hb : ∀ j, j < 2 ^ (l + 1) → (annOne R N m d xs j).cost ≤
      (GX.annX R N (binIn m (asOut N xs d)) j).cost + (6 * cB W + W) := by
    intro j hj
    rw [annOne_eq, cost_bind, cost_tick, Nat.add_comm]
    exact Nat.add_le_add_left (readProgram_cost d xs hm (by omega : j + 2 ≤ W)) _
  have h0 := hb 0 (Nat.two_pow_pos _)
  have ha := map_overhead (annOne R N m d xs) (GX.annX R N (binIn m (asOut N xs d)))
    (b := 6 * cB W + W) (List.range (2 ^ (l + 1))) (fun j hj => hb j (List.mem_range.mp hj))
  rw [List.length_range] at ha
  have hmul := Nat.mul_le_mul_right (6 * cB W + W) (show 2 ^ (l + 1) ≤ W by omega)
  simp only [annotate, annLB, cost_bind, addN_cost, addN_val, pow2C_val,
    Gen.rangeC_val', cost_pure, extraAnn, Nat.succ_mul W]
  omega

/-- Feed the computed root directly to binR. The invocation indices used by
callGB are the size records tabulated in layoutAt (sizesXC_val). -/
noncomputable def emit (N l k m : ℕ) (D : Layout) (pk : ℕ) (bits : List Bool)
    (A : GX.ATrN N × List (GX.ATrN N)) : Cnt (Prg LRule ℕ) :=
  binR D.root k m (modeListR pk bits) (fmB D.reader l A)
    (callGB D.reader D.rank D.place N l (famB l A))

theorem emit_eq (N k m : ℕ) (t : List Bool) (A : GX.ATrN N × List (GX.ATrN N)) :
    emit N (labB m) k m (layout N (labB m)).val (2 ^ k) t A =
      emitB (GX.RX N) (rkIX N) (GX.plIX N) N (labB m) k m (modeListR (2 ^ k) t) A := by
  have h := layout_spec N m
  rw [labelC_val] at h
  rw [emit, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rfl

/-- Only the finite input objects, k and N are supplied. The default reference
is obtained once by reading the head of the nonempty input. -/
noncomputable def generate (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ [])
    (t : List Bool) : Cnt (Prg LRule ℕ) := do
  let m ← lenC xs
  let d ← (⟨xs.head hx, 1⟩ : Cnt (Program N))
  let l ← labelC m
  let D ← layout N l
  let pk ← pow2C k
  let bits ← copyBits t
  let A ← annotate D.reader N l m d xs
  emit N l k m D pk bits A

theorem generate_val (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool)
    (ht : t.length = xs.length * 2 ^ k * 2) :
    (generate N k xs hx t).val =
      (genBinL N k xs.length (modes k xs.length t) (asOut N xs (xs.head hx))).val := by
  have h := (layout_spec N xs.length).1
  rw [labelC_val] at h
  simp only [generate, val_bind, lenC_val, labelC_val, pow2C_val, copyBits_val,
    emit_eq, h, annotate_val, genBinL, genBin, genB, encode_modes t ht]

/-- Upper bound for the new scalar operations, ranges, list walks and literal copy.
The public computations and the existing generator are charged separately. -/
def conversion (W : ℕ) :=
  W * cB W + 1 + (3 * W * cB W + 2 * cB W) + (5 * W * cB W + 5 * cB W + 3) +
    W * cB W + 4 * (W * W) + extraAnn W

theorem conversion_bound (N k m : ℕ) :
    conversion (width N k m) ≤ 243216 * base N k m ^ 3 := by
  have hd : 1 ≤ 2 ^ qOf N := Nat.one_le_two_pow
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 4 ≤ base N k m := by unfold base; omega
  have h : width N k m ≤ 6 * base N k m := by unfold width; omega
  have h1 : 1 ≤ width N k m := by unfold width; omega
  refine le_trans (b := 1126 * width N k m ^ 3) ?_ ?_
  · generalize width N k m = W at h1 ⊢
    have h2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) _
    have h3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right h1 (by norm_num)
    unfold conversion extraAnn cB
    linarith
  · exact (Nat.mul_le_mul_left 1126 (Nat.pow_le_pow_left h 3)).trans (le_of_eq (by ring))

theorem generate_cost (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool)
    (ht : t.length = xs.length * 2 ^ k * 2) :
    (generate N k xs hx t).cost ≤
      (genBinL N k xs.length (modes k xs.length t) (asOut N xs (xs.head hx))).cost +
      publicCost N (param xs.length) + conversion (width N k xs.length) := by
  let W := width N k xs.length
  obtain ⟨hn, hm, hk, hp, hq, ht', hl⟩ := width_spec N k xs.length
  have hw : W < 2 ^ W := Nat.lt_two_pow_self
  have hlen : (lenC xs).cost ≤ W * cB W :=
    (lenC_cost_le (l := xs) (Z := W) (by exact lt_of_le_of_lt (by unfold W; omega) hw)).trans
      (Nat.mul_le_mul_right _ (by unfold W; omega))
  have hc := labelC_cost hm
  have hs := layout_cost hn hq hl
  have hb : (pow2C k).cost ≤ W * cB W :=
    (pow2C_cost_le k).trans (Nat.mul_le_mul (by unfold W; omega) (cB_mono hk))
  have hbits : (copyBits t).cost ≤ 4 * (W * W) := by
    rw [copyBits_cost, ht, show 2 * (xs.length * 2 ^ k * 2) = 4 * (xs.length * 2 ^ k) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by unfold W; omega) hp)
  have ha := annotate_cost (GX.RX N) N (labB xs.length) xs.length (xs.head hx) xs hm hl ht'
  have h := (layout_spec N xs.length).1
  rw [labelC_val] at h
  simp only [generate, cost_bind, lenC_val, labelC_val, pow2C_val,
    copyBits_val, emit_eq, h, annotate_val, genBinL, genBin, genB, encode_modes t ht, conversion]
  unfold W at hlen hb hbits
  omega

/-- Explicit bounds, with the precision surrogate used solely in their analysis. -/
noncomputable def genBound (N p k m : ℕ) :=
  ECB N p k m (cμL N p k m) (QAiX N p) (QniX N p) (QSiX N p) (crX N p)

noncomputable def sizeBound (N p k : ℕ) := ESB N p k (QSiX N p)
noncomputable def workBound (N p k m : ℕ) := EWB (wcB N p k m) N p k (QSiX N p)

noncomputable def total (N p k m : ℕ) :=
  genBound N p k m + publicCost N p + sizeBound N p k + (wcB N p k m + 1) * workBound N p k m

noncomputable def budget (N k m : ℕ) :=
  total N (param m) k m + conversion (width N k m)

theorem total_poly : PolyB fun N p k m _ => total N p k m :=
  PolyB.add (PolyB.add (PolyB.add ECBL_poly (PolyB.ofNP public_poly)) (ESB_poly poly_QSiX))
    (PolyB.mul (PolyB.add poly_wcB (PolyB.const 1)) (EWB_poly poly_QSiX poly_wcB))

/-- Formula for the constant and degree in terms of any witnesses for total. -/
theorem budget_bound {C K : ℕ}
    (H : ∀ N p k m c : ℕ, 2 ≤ N → 1 ≤ p →
      total N p k m ≤ C * (N + p + 2 ^ k + m + c) ^ K)
    (N k m : ℕ) (hN : 2 ≤ N) :
    budget N k m ≤ (C * 3 ^ K + 243216) * base N k m ^ max K 3 := by
  have h := H N (param m) k m 0 hN (param_pos m)
  have hd := Upper.le_two_pow_qOf N
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ht := two_pow_labB_le m
  have hp : param m ≤ 2 ^ (labB m + 1) := Nat.sub_le _ _
  have hb : 1 ≤ base N k m := by unfold base; omega
  have hx : N + param m + 2 ^ k + m + 0 ≤ 3 * base N k m := by unfold base; omega
  have ha := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx K))
  rw [mul_pow, ← Nat.mul_assoc] at ha
  rw [budget, Nat.add_mul]
  exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hb (le_max_left _ _))))
    ((conversion_bound N k m).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hb (le_max_right _ _))))

theorem budget_poly : ∃ C K : ℕ, ∀ N k m : ℕ, 2 ≤ N →
    budget N k m ≤ C * base N k m ^ K := by
  obtain ⟨C, K, H⟩ := total_poly
  exact ⟨C * 3 ^ K + 243216, max K 3, budget_bound H⟩

theorem ref_bounds (N k m : ℕ) (o : Out N) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (hN : 2 ≤ N) :
    (genBinL N k m μ o).cost ≤ genBound N (param m) k m ∧
    Prg.size LRule.sem (genBinL N k m μ o).val ≤ sizeBound N (param m) k ∧
    Prg.work LRule.sem (wcBL N k m) (genBinL N k m μ o).val ≤ workBound N (param m) k m := by
  have h := invHyp_X N (param m) hN (param_pos m)
  have hc := genB_cost_le N (param m) k m (binIn m o) _ (modeListR_cost_ZbX N (param m) k m μ) h
  have hs := genB_size_le N (param m) k m (binIn m o) (modeListR (2 ^ k) (modeList μ)) h
  have hw := genB_work_le (wcBL N k m) N (param m) k m (binIn m o)
    (modeListR (2 ^ k) (modeList μ)) h
  rw [param_width] at hc hs hw
  exact ⟨hc, hs, hw⟩

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.paid_bounds`. Simultaneous bound, including a separate write of all output operations. -/
theorem paid_bounds (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool)
    (ht : t.length = xs.length * 2 ^ k * 2) (hN : 2 ≤ N) (ω : List Bool) :
    (generate N k xs hx t).cost +
      Prg.size LRule.sem (generate N k xs hx t).val +
      (controller (wcBL N k xs.length) (generate N k xs hx t).val ω).cost ≤
      budget N k xs.length := by
  have h := generate_cost N k xs hx t ht
  rw [generate_val N k xs hx t ht]
  obtain ⟨hc, hs, hw⟩ := ref_bounds N k xs.length (asOut N xs (xs.head hx))
    (modes k xs.length t) hN
  have hpos : 1 ≤ wcBL N k xs.length := by unfold wcBL wcB; omega
  have he := (controller_cost _ hpos _ ω).trans (Nat.mul_le_mul_left _ hw)
  change _ ≤ (wcB N (param xs.length) k xs.length + 1) * workBound N (param xs.length) k xs.length at he
  unfold budget total
  omega

/-- Equality with the clean block of the very same unitary used in the selector. -/
theorem clean_eq (N : ℕ) (x : Program N) :
    trIS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
      (Precision.progBlock (Level.KX.unit x)) = decBlock (hlN N) x := by
  have hu : Level.KX.unit x = liftOp (eIfaceS _ (eDataX _ (hlN N)) (ωX (hlN N)))
      (decU (hlN N) (kk (lN N) + 1) x) :=
    finCoreX_unit walshFam absSupply_walshFam _ (hlN N) x
  rw [hu]
  exact trIS_progBlock (hlN N) (eDataX _ (hlN N)) (ωX (hlN N)) walshFam x

theorem decode_clean (N : ℕ) (xs : List (Program N))
    (hwf : ∀ x ∈ xs, WFDesc (kk (lN N) + 1) x) :
    List.Forall₂ (fun B x => RepX (eB (lN N) (kk (lN N) + 1)) B
      (trIS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
        (Precision.progBlock (Level.KX.unit x))))
      (decodeList (lN N) xs).val xs := by
  simp only [clean_eq]
  exact decodeList_rep (hlN N) xs hwf

/-- The complete deterministic output. The list map visits the input in order. -/
noncomputable def compileList (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ [])
    (t : List Bool) : Cnt (List (DM (Rk.card (Ix (shp (lN N)) (kk (lN N) + 1)))
      (Rk.card (Ix (shp (lN N)) (kk (lN N) + 1)))) × Prg LRule ℕ) := do
  let B ← decodeList (lN N) xs
  let p ← generate N k xs hx t
  pure (B, p)

noncomputable def listBound (N k m : ℕ) :=
  m * ((2 ^ qOf N) ^ 296 + 1) + budget N k m

-- Permit the numerical power at the decoder's degree in this lemma only.
set_option exponentiation.threshold 300 in
theorem listBound_poly : ∃ C K : ℕ, ∀ N k m : ℕ, 2 ≤ N →
    listBound N k m ≤ C * base N k m ^ K := by
  obtain ⟨C, K, h⟩ := budget_poly
  refine ⟨2 + C, max 297 K, fun N k m hN => ?_⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hq : 1 ≤ 2 ^ qOf N := Nat.one_le_two_pow
  have hd : 2 ^ qOf N ≤ base N k m := by unfold base; omega
  have hm : m ≤ base N k m := by unfold base; omega
  have hb : 1 ≤ base N k m := Nat.one_le_two_pow.trans hd
  have h1 : 1 ≤ base N k m ^ 296 := Nat.one_le_pow _ _ hb
  have h2 := Nat.pow_le_pow_left hd 296
  have h3 : m * ((2 ^ qOf N) ^ 296 + 1) ≤ 2 * base N k m ^ 297 := by
    refine (Nat.mul_le_mul hm (show (2 ^ qOf N) ^ 296 + 1 ≤ 2 * base N k m ^ 296 by
      omega)).trans (le_of_eq ?_)
    rw [pow_succ]
    ring
  rw [listBound, Nat.add_mul]
  exact Nat.add_le_add (h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (le_max_left _ _))))
    ((h N k m hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (le_max_right _ _))))

theorem compileList_cost (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool)
    (ht : t.length = xs.length * 2 ^ k * 2) (hN : 2 ≤ N) (ω : List Bool) :
    (compileList N k xs hx t).cost + Prg.size LRule.sem (compileList N k xs hx t).val.2 +
      (controller (wcBL N k xs.length) (compileList N k xs hx t).val.2 ω).cost ≤
      listBound N k xs.length := by
  have hd := decodeList_cost_le (l := lN N) (hlN N) xs
  have e : (2 ^ lN N : ℕ) = 2 ^ qOf N := by rw [Crude.lN_eq]
  rw [e] at hd
  have hg := paid_bounds N k xs hx t ht hN ω
  have hb := Nat.add_le_add hd hg
  simp only [Nat.add_assoc] at hb
  simp only [compileList, val_bind, val_pure, cost_bind, cost_pure, listBound, Nat.add_zero,
    Nat.add_assoc]
  exact hb

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.selector_spec`. The exact numbered description and compressed-label semantics for every literal table.
This part does not require a leaf validity hypothesis. -/
theorem selector_spec (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool)
    (ht : t.length = xs.length * 2 ^ k * 2) (hN : 2 ≤ N) :
    let m := xs.length
    let μ := modes k m t
    let c := binCircL N k m μ (asOut N xs (xs.head hx))
    let p := (generate N k xs hx t).val
    m ≤ 2 ^ Nat.clog 2 m ∧
    Prg.circ LRule.sem p = c.map (numL N k m) ∧ Function.Injective (numL N k m) ∧ c.Elem ∧
    Implements c (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ RL N)) (TL N k m))
      (Precision.binSel (fun j : Fin xs.length => Level.KX.unit xs[j.val]) μ) ∧
    ∀ ω : List Bool, (controller (wcBL N k m) p ω).val = (c.map (numL N k m)).run ω := by
  obtain ⟨_, _, H⟩ := genBinL_clog_spec
  obtain ⟨hl, hval, hi, he, hsem, -⟩ := H N k xs.length (asOut N xs (xs.head hx))
    (modes k xs.length t) hN
  have hunit : (fun j : Fin xs.length => Level.KX.unit (asOut N xs (xs.head hx) j)) =
      (fun j : Fin xs.length => Level.KX.unit xs[j.val]) := by
    funext j
    rw [asOut_get]
  rw [hunit] at hsem
  dsimp only
  rw [generate_val N k xs hx t ht]
  refine ⟨hl, hval, hi, he, hsem, fun ω => ?_⟩
  rw [controller_val, hval]

/-- This result holds under the hypotheses of `Graded.Algo.X.Paid.selector_counts`. The quantum counts are for the same circuit, with no new gate or wire overhead. -/
theorem selector_counts :
    ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ [])
      (t : List Bool), 2 ≤ N → t.length = xs.length * 2 ^ k * 2 →
      let m := xs.length
      let c := binCircL N k m (modes k m t) (asOut N xs (xs.head hx))
      (c.tofCount : ℝ) ≤ C * 2 ^ k * (2 ^ qOf N * Real.sqrt m) ∧
      (Fintype.card ((Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ RL N)) ⊕ TL N k m) : ℝ) ≤
        C * 2 ^ k * (2 ^ qOf N * Real.sqrt m) ∧
      ((Fintype.card (TL N k m) + c.opCount : ℕ) : ℝ) ≤
        C * 2 ^ k * (((2 : ℝ) ^ qOf N) ^ 2 * m / Real.logb 2 (2 + 2 ^ qOf N * m)) := by
  obtain ⟨C, hC, H⟩ := suppliedListCounts_spec
  exact ⟨C, hC, fun N k xs hx t hN _ =>
    H N k xs.length (asOut N xs (xs.head hx)) (modes k xs.length t)
      hN (List.length_pos_iff.mpr hx)⟩

/-- At each permitted exponent choose N equal to the desired power of two. -/
theorem dimension (l : ℕ) (hl : 4095 ≤ l) : 2 ≤ 2 ^ l ∧ qOf (2 ^ l) = l ∧ lN (2 ^ l) = l := by
  have hq : qOf (2 ^ l) = l := by
    rw [qOf, Nat.clog_pow 2 l (by norm_num), max_eq_right hl]
  exact ⟨(show 2 = (2 : ℕ) ^ 1 by norm_num).le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega)), hq, (Crude.lN_eq _).trans hq⟩

/-- Proposition 8.2(ii) and the supplied-list clauses of Proposition 3.1(iii).
For `N ≥ 2`, a nonempty well-formed list of length `m` and `2m2^k` mode bits, one uniform polynomial pays for both outputs, description size and the controller
on any one record. The growth in the control parameter is through 2^k. -/
theorem supplied_spec :
    ∃ C K : ℕ, ∀ (N k : ℕ) (xs : List (Program N)) (hx : xs ≠ []) (t : List Bool),
    2 ≤ N → t.length = xs.length * 2 ^ k * 2 →
    (∀ x ∈ xs, WFDesc (kk (lN N) + 1) x) →
    let m := xs.length
    let μ := modes k m t
    let c := binCircL N k m μ (asOut N xs (xs.head hx))
    let a := compileList N k xs hx t
    a.val.1 = xs.map (canonBX (hl := hlN N)) ∧
    List.Forall₂ (fun B x => RepX (eB (lN N) (kk (lN N) + 1)) B
      (trIS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
        (Precision.progBlock (Level.KX.unit x)))) a.val.1 xs ∧
    (decodeList (lN N) xs).cost ≤ m * ((2 ^ qOf N) ^ 296 + 1) ∧
    m ≤ 2 ^ Nat.clog 2 m ∧
    Prg.circ LRule.sem a.val.2 = c.map (numL N k m) ∧ Function.Injective (numL N k m) ∧
    c.Elem ∧ Implements c (cleanEmb (Fin k ⊕ (Fin (Nat.clog 2 m) ⊕ RL N)) (TL N k m))
      (Precision.binSel (fun j : Fin xs.length => Level.KX.unit xs[j.val]) μ) ∧
    ∀ ω : List Bool,
      (controller (wcBL N k m) a.val.2 ω).val = (c.map (numL N k m)).run ω ∧
      a.cost + Prg.size LRule.sem a.val.2 + (controller (wcBL N k m) a.val.2 ω).cost ≤
        C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by
  obtain ⟨C, K, H⟩ := listBound_poly
  refine ⟨C, K, fun N k xs hx t hN ht hwf => ?_⟩
  obtain ⟨hm, hc, hi, he, hs, hr⟩ := selector_spec N k xs hx t ht hN
  have hd := decodeList_cost_le (l := lN N) (hlN N) xs
  rw [show (2 ^ lN N : ℕ) = 2 ^ qOf N by rw [Crude.lN_eq]] at hd
  exact ⟨decodeList_val (hlN N) xs hwf, decode_clean N xs hwf, hd, hm, hc, hi, he, hs,
    fun ω => ⟨hr ω, (compileList_cost N k xs hx t ht hN ω).trans (H N k xs.length hN)⟩⟩

end Graded.Algo.X.Paid
