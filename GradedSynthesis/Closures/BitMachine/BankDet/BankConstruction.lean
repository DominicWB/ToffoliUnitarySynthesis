import GradedSynthesis.Closures.BitMachine.Language.BitWhile
import GradedSynthesis.Closures.BitMachine.Language.Codecs
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath
import GradedSynthesis.Closures.BitMachine.BankDet.BinRouteCirc
import GradedSynthesis.Closures.BitMachine.BankDet.BenesMach
import GradedSynthesis.Endpoint.Statements
import GradedSynthesis.Bank.Routed

/-!
# Deterministic polynomial-time Lemma 6.2 packing and routing compiler

Completes the constructive deterministic bit-machine compilation of Lemma 6.2 (Section 6.4):

* **Concrete injective `Val` codec `bankVal`** (`bankVal_inj`) encoding `PackedBank M h`
  (`R, k, m, swL, swR, enL, enR`), reusing `valOfSwI`, `valOfBits`, `valOfFinVec`, `valOfPair`,
  and `valOfNat`.
* **Target statement `Lemma51DetStatement`** quantifying ONE finite deterministic `BitWhile`
  program `a : DetProg` before `(M, h)` for each rational `0 < θ < 1`.
* **Complete deterministic `BitWhile` compiler `progBuildPackedBank (θ : ℚ)`** mirroring
  `chooseR`, `chooseA`, `chooseK`, base-`C` point generation `ptOf`, `greedyColorLeft`,
  `classEdges`, `greedyBinColor`, block chunking `allBlocks`, and per-matching Beneš switch
  and enable generation via `progExtPerm`, `progSetBenes`, and `progEnSet`.
* **Unconditional theorems**:
  - `lemma51DetStatement : Lemma51DetStatement`,
  - `packingStatement_of_lemma51Det : PackingStatement`,
  - `exists_routed_bank_det` and `exists_routed_bank_of_det` (deterministic constructive upgrade
    of `Bank.exists_routed_bank`).
-/

open scoped BigOperators
open Finset

namespace Graded.BankDet

open Graded.BitWhile

/-! ## Section 1: Injective `PackedBank` codec, target `Lemma51DetStatement`, and corollaries -/

section CodecAndStatements

/-- Concrete `Val` encoding of a bipartite edge `(u, v) : Fin R × Fin R`. -/
def valOfEdge {R : ℕ} (e : Fin R × Fin R) : Val :=
  valOfPair (valOfNat e.1.1) (valOfNat e.2.1)

theorem valOfEdge_inj {R : ℕ} : Function.Injective (valOfEdge (R := R)) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  obtain ⟨hu, hv⟩ := valOfPair_inj' h
  exact Prod.ext (Fin.ext (valOfNat_inj hu)) (Fin.ext (valOfNat_inj hv))

lemma bitLen_valOfEdge_le {R : ℕ} (e : Fin R × Fin R) :
    (valOfEdge e).bitLen ≤ 2 * R.size + 7 := by
  unfold valOfEdge
  simp only [bitLen_valOfPair, bitLen_valOfNat]
  have h1 := nat_size_mono' (le_of_lt e.1.2)
  have h2 := nat_size_mono' (le_of_lt e.2.2)
  omega

/-- Concrete `Val` encoding of a `PackedBank M h` as the 7-element array
`[R, k, m, swL, swR, enL, enR]`. -/
def bankVal {M h : ℕ} (b : PackedBank M h) : Val :=
  .arr
    [valOfNat b.R,
     valOfNat b.k,
     valOfFinVec (fun row : Fin h → Fin b.R × Fin b.R => valOfFinVec valOfEdge row) b.m,
     valOfFinVec (valOfSwI b.k) b.swL,
     valOfFinVec (valOfSwI b.k) b.swR,
     valOfFinVec valOfBits b.enL,
     valOfFinVec valOfBits b.enR]

/-- Injectivity of `bankVal`. -/
theorem bankVal_inj {M h : ℕ} : Function.Injective (bankVal (M := M) (h := h)) := by
  rintro ⟨R₁, k₁, m₁, swL₁, swR₁, enL₁, enR₁⟩ ⟨R₂, k₂, m₂, swL₂, swR₂, enL₂, enR₂⟩ hval
  simp only [bankVal, Val.arr.injEq, List.cons.injEq, and_true] at hval
  rcases hval with ⟨hR, hk, hm, hswL, hswR, henL, henR⟩
  have hR' : R₁ = R₂ := valOfNat_inj hR
  have hk' : k₁ = k₂ := valOfNat_inj hk
  subst hR'
  subst hk'
  have hm' : m₁ = m₂ := valOfFinVec_inj (valOfFinVec_inj valOfEdge_inj) hm
  have hswL' : swL₁ = swL₂ := valOfFinVec_inj (valOfSwI_inj k₁) hswL
  have hswR' : swR₁ = swR₂ := valOfFinVec_inj (valOfSwI_inj k₁) hswR
  have henL' : enL₁ = enL₂ := valOfFinVec_inj valOfBits_inj henL
  have henR' : enR₁ = enR₂ := valOfFinVec_inj valOfBits_inj henR
  subst hm'; subst hswL'; subst hswR'; subst henL'; subst henR'
  rfl

/-- **Lemma 6.2 (Deterministic polynomial-time packing and routing, Section 6.4).**
One finite deterministic `BitWhile` program `a : DetProg` is quantified BEFORE `(M, h)`. -/
def Lemma51DetStatement : Prop :=
  ∀ θ : ℚ, 0 < θ → θ < 1 →
    ∃ (a : BitWhile.DetProg) (k K : ℕ) (γ : ℝ),
      0 < K ∧ 0 < γ ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        let q := Real.sqrt ((M : ℝ) * h)
        (K : ℝ) ≤ q →
        (h : ℝ) ≤ q ^ (1 - (θ : ℝ)) →
        ∃ b : PackedBank M h,
          BitWhile.Runs a (pairVal M h) (bankVal b) (polyBd k (M * h)) ∧
          q ≤ (b.R : ℝ) ∧
          (b.R : ℝ) ≤ (1 + (K : ℝ) * q ^ (-γ)) * q ∧
          Bank.IsBank b.m ∧
          ∀ w : ℕ, 0 < w → b.Routed w K

/-- Constructive `PackedBank` whose Beneš switch settings are built by the cycle-alternating
computable compiler `benesSw` applied to `extPermNat`. -/
def mkDetPackedBank {R M h k : ℕ} (hh : h ≤ 2 ^ k) (m : Fin M → Fin h → Fin R × Fin R) :
    PackedBank M h where
  R := R
  k := k
  m := m
  swL a := benesSw k (extPermNat hh
    (fun j => ⟨(m a j).1.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) h)
  swR a := benesSw k (extPermNat hh
    (fun j => ⟨(m a j).2.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) h)
  enL a r := decide (∃ j : Fin h, (m a j).1 = r)
  enR a r := decide (∃ j : Fin h, (m a j).2 = r)

/-- Verification of `PackedBank.Routed` for `mkDetPackedBank` via `PackedBank.routed_of_settings`,
`permToBits_extPermNat`, and `runSw_benesSw`. -/
theorem mkDetPackedBank_routed {R M h k K₀ K : ℕ} (hh : h ≤ 2 ^ k)
    {m : Fin M → Fin h → Fin R × Fin R} (hm : Bank.IsBank m)
    (hK0 : (k + 1) * 2 ^ k ≤ K₀ * R) (hK : 37 * K₀ + 8 ≤ K)
    (hL_inj : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hR_inj : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k)
    (w : ℕ) (hw : 0 < w) :
    (mkDetPackedBank hh m).Routed w K := by
  refine PackedBank.routed_of_settings (mkDetPackedBank hh m) hm hh hK0 hK hL_inj hR_inj
    (fun a => ?_) (fun a => ?_) (fun _ _ => rfl) (fun _ _ => rfl) w hw
  · let fL : Fin h → Fin (2 ^ k) :=
      fun j => ⟨(m a j).1.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hfL : Function.Injective fL := fun j₁ j₂ h =>
      hL_inj a (congrArg Fin.val h)
    exact ⟨permToBits k (extPermNat hh fL h),
      fun j => permToBits_extPermNat hh fL hfL j,
      fun u => runSw_benesSw k (extPermNat hh fL h) u⟩
  · let fR : Fin h → Fin (2 ^ k) :=
      fun j => ⟨(m a j).2.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hfR : Function.Injective fR := fun j₁ j₂ h =>
      hR_inj a (congrArg Fin.val h)
    exact ⟨permToBits k (extPermNat hh fR h),
      fun j => permToBits_extPermNat hh fR hfR j,
      fun u => runSw_benesSw k (extPermNat hh fR h) u⟩

/-- Reduction from `Lemma51DetStatement` to `PackingStatement`. -/
lemma packingStatement_of_lemma51Det_aux (h51 : Lemma51DetStatement) : PackingStatement := by
  intro θ hθ0 hθ1
  obtain ⟨_, _, K, γ, hK, hγ, hspec⟩ := h51 θ hθ0 hθ1
  refine ⟨γ, (K : ℝ), max (K : ℝ) 1, hγ, fun M h hQ hh => ?_⟩
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := le_trans (le_max_right _ _) hQ
  have hMh : (1 : ℝ) ≤ (M : ℝ) * h := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) * h by positivity),
      Real.sqrt_nonneg ((M : ℝ) * h)]
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hMh; linarith
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, mul_zero] at hMh; linarith
  obtain ⟨b, -, hQR, hRhi, hisBank, -⟩ :=
    hspec M h hM hh0 (le_trans (le_max_left _ _) hQ) hh
  exact ⟨b.R, hQR, hRhi, ⟨hisBank.toInduced⟩⟩

/-- Reduction from `Lemma51DetStatement` to the deterministic constructive upgrade of
`Bank.exists_routed_bank` for every real `0 < θ < 1`. -/
lemma exists_routed_bank_det_of_lemma51Det (h51 : Lemma51DetStatement)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (a : BitWhile.DetProg) (k : ℕ) (Q₀ γ A : ℝ) (C : ℕ), 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - θ) →
        ∃ (b : PackedBank M h) (hh : h ≤ 2 ^ b.k),
          BitWhile.Runs a (pairVal M h) (bankVal b) (polyBd k (M * h)) ∧
          Real.sqrt ((M : ℝ) * h) ≤ b.R ∧
          (b.R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          Bank.IsBank b.m ∧ Bank.BatchW.Tests b.m (b.router hh) ∧
          Bank.BatchW.ancN (b.router hh).k b.R ≤ C * b.R := by
  obtain ⟨q, hq0, hqθ⟩ := exists_rat_btwn hθ0
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have hq1' : q < 1 := by exact_mod_cast lt_trans hqθ hθ1
  obtain ⟨a, k, K, γ, hK, hγ, hspec⟩ := h51 q hq0' hq1'
  refine ⟨a, k, max (K : ℝ) 1, γ, (K : ℝ), K, hγ, by exact_mod_cast hK, ?_⟩
  intro M h hM hh hQ hhQ
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) := le_trans (le_max_right _ _) hQ
  have hhQ' : (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (q : ℝ)) :=
    le_trans hhQ (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith))
  obtain ⟨b, hRuns, hQR, hRhi, hisBank, hRouted⟩ :=
    hspec M h hM hh (le_trans (le_max_left _ _) hQ) hhQ'
  obtain ⟨hh2k, _, _, _, _, _, _, htests, hanc⟩ := hRouted 1 Nat.zero_lt_one
  exact ⟨b, hh2k, hRuns, hQR, hRhi, hisBank, htests, hanc⟩

end CodecAndStatements

/-! ## Section 3: Bit-length, framing, list, and expression helpers -/

section Helpers

lemma nat_size_mul_le' (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

lemma nat_size_pow_le (x e : ℕ) : (x ^ e).size ≤ e * x.size + 1 := by
  induction e with
  | zero =>
    have h1 : (1 : ℕ).size = 1 := by decide
    simp [h1]
  | succ e ih =>
    rw [pow_succ]
    have hm := nat_size_mul_le' (x ^ e) x
    have : (e + 1) * x.size = e * x.size + x.size := by ring
    omega

lemma nat_size_add_le' (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ, mul_two]
  omega

lemma frame_of_mods_Ico {P : DetProg} {rOut base W : ℕ}
    (hmods : P.mods ⊆ insert rOut (Finset.Ico base (base + W)))
    {env env' : ℕ → Val} (hfr : ∀ r ∉ P.mods, env' r = env r)
    (r : ℕ) (hr1 : r ≠ rOut) (hr2 : r < base) : env' r = env r :=
  hfr r fun hm => by
    have h := hmods hm
    simp only [Finset.mem_insert, Finset.mem_Ico] at h
    omega

lemma frame_of_mods_Ico2 {P : DetProg} {rOut1 rOut2 base W : ℕ}
    (hmods : P.mods ⊆ insert rOut1 (insert rOut2 (Finset.Ico base (base + W))))
    {env env' : ℕ → Val} (hfr : ∀ r ∉ P.mods, env' r = env r)
    (r : ℕ) (hr1 : r ≠ rOut1) (hr2 : r ≠ rOut2) (hr3 : r < base) : env' r = env r :=
  hfr r fun hm => by
    have h := hmods hm
    simp only [Finset.mem_insert, Finset.mem_Ico] at h
    omega

lemma frame_of_mods_finset {P : DetProg} {S : Finset ℕ} (hmods : P.mods ⊆ S)
    {env env' : ℕ → Val} (hfr : ∀ r ∉ P.mods, env' r = env r)
    {r : ℕ} (hr : r ∉ S) : env' r = env r :=
  hfr r (fun hm => hr (hmods hm))

/-- Sequence two specs when `s₁` already establishes `s₂`'s precondition `Mid`. -/
theorem detSpec_seq_chain {s₁ s₂ : DetProg}
    {Pre₁ Mid : (ℕ → Val) → Prop}
    {Post₂ Post : (ℕ → Val) → (ℕ → Val) → Prop}
    {B₁ B₂ B : (ℕ → Val) → ℕ}
    (h₁ : DetSpec s₁ Pre₁ (fun _ env₁ => Mid env₁) B₁)
    (h₂ : DetSpec s₂ Mid Post₂ B₂)
    (hPost : ∀ env env₁ env₂, Pre₁ env → Mid env₁ → Post₂ env₁ env₂ →
      (∀ r ∉ s₂.mods, env₂ r = env₁ r) → Post env env₂)
    (hCost : ∀ env env₁, Pre₁ env → Mid env₁ → 1 + B₁ env + B₂ env₁ ≤ B env) :
    DetSpec (.seq s₁ s₂) Pre₁ Post B :=
  detSpec_seq h₁ h₂ (fun _ _ _ hm _ => hm)
    (fun env env₁ env₂ hp hm hp₂ _ hfr₂ => hPost env env₁ env₂ hp hm hp₂ hfr₂)
    (fun env env₁ hp hm _ => hCost env env₁ hp hm)

/-- Frame a `DetSpec` whose `mods ⊆ insert rOut (Ico base (base + W))` over any predicate `F`
depending only on registers `< base` other than `rOut`. -/
theorem detSpec_ico_frame {P : DetProg} {rOut base W : ℕ}
    (hmods : P.mods ⊆ insert rOut (Finset.Ico base (base + W)))
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop} {B : (ℕ → Val) → ℕ}
    (h : DetSpec P Pre Post B)
    (F : (ℕ → Val) → Prop)
    (hF : ∀ env env', (∀ r, r ≠ rOut → r < base → env' r = env r) → F env → F env') :
    DetSpec P (fun env => Pre env ∧ F env) (fun env env' => Post env env' ∧ F env') B :=
  detSpec_frame h (fun env env' hfr => hF env env' (fun r h1 h2 => frame_of_mods_Ico hmods hfr r h1 h2))

/-- Simple helper: `DetSpec` for a 1-step `while` body built from a fixed sequence of `Ico`-framed
steps, when the loop condition is `eLt (.var rIdx) (.var rLim)`. -/
lemma nat_size_le_add (n : ℕ) : n.size + 2 ≤ n + 2 := by
  have := nat_size_le_self' n; omega

/-- Constant-bound `ite` rule avoiding runtime branch-cost splits. -/
theorem detSpec_ite_const {cond : Expr} {t f : DetProg}
    {Pre : (ℕ → Val) → Prop} {Post : (ℕ → Val) → (ℕ → Val) → Prop} {Bt Bf B : ℕ}
    (ht : DetSpec t (fun env => Pre env ∧ (evalExpr env cond).1.toBool = true) Post (fun _ => Bt))
    (hf : DetSpec f (fun env => Pre env ∧ (evalExpr env cond).1.toBool = false) Post (fun _ => Bf))
    (hB : ∀ env, Pre env → (evalExpr env cond).2 + max Bt Bf ≤ B) :
    DetSpec (.ite cond t f) Pre Post (fun _ => B) :=
  detSpec_weaken (detSpec_ite ht hf) (fun _ h => h) (fun _ _ _ hp _ => hp) (fun env hP => by
    have := hB env hP
    split_ifs
    · exact le_trans (Nat.add_le_add_left (le_max_left _ _) _) this
    · exact le_trans (Nat.add_le_add_left (le_max_right _ _) _) this)

lemma list_take_append_singleton {α : Type*} (xs : List α) (b : α) (M : ℕ) :
    (xs ++ [b]).take M =
      if (xs.take M).length < M then xs.take M ++ [b] else xs.take M := by
  by_cases h : xs.length < M
  · have hlen : (xs.take M).length < M := by rw [List.length_take]; omega
    rw [if_pos hlen, List.take_of_length_le (by simp; omega),
      List.take_of_length_le (Nat.le_of_lt h)]
  · have hlen : ¬ (xs.take M).length < M := by rw [List.length_take]; omega
    rw [if_neg hlen, List.take_append_of_le_length (by omega)]

lemma valOfList_eq_arr {α : Type*} (enc : α → Val) (xs : List α) :
    valOfList enc xs = .arr (xs.map enc) := rfl

lemma evalExpr_const_nat (env : ℕ → Val) (n : ℕ) :
    evalExpr env (.const (n : ℤ)) = (valOfNat n, n.size + 2) := by
  simp [evalExpr, valOfNat]

lemma evalExpr_const_int (env : ℕ → Val) (z : ℤ) :
    evalExpr env (.const z) = (valOfInt z, z.natAbs.size + 2) := rfl

lemma evalExpr_mul_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    evalExpr env (.mul (.var rA) (.var rB)) =
      (valOfNat (a * b),
        (valOfNat a).bitLen + (valOfNat b).bitLen + (valOfNat a).bitLen * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  exact Prod.ext (congrArg Val.int (by push_cast; rfl)) rfl

lemma evalExpr_mul_const_nat (env : ℕ → Val) (rA : ℕ) (c : ℕ) {a : ℕ}
    (hA : env rA = valOfNat a) :
    evalExpr env (.mul (.var rA) (.const (c : ℤ))) =
      (valOfNat (a * c),
        (valOfNat a).bitLen + (valOfNat c).bitLen + (valOfNat a).bitLen * (valOfNat c).bitLen) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
  exact Prod.ext (congrArg Val.int (by push_cast; rfl)) rfl

lemma evalExpr_const_mul_nat (env : ℕ → Val) (c : ℕ) (rA : ℕ) {a : ℕ}
    (hA : env rA = valOfNat a) :
    evalExpr env (.mul (.const (c : ℤ)) (.var rA)) =
      (valOfNat (c * a),
        (valOfNat c).bitLen + (valOfNat a).bitLen + (valOfNat c).bitLen * (valOfNat a).bitLen) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
  exact Prod.ext (congrArg Val.int (by push_cast; rfl)) rfl

lemma evalExpr_div_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    evalExpr env (.div (.var rA) (.var rB)) =
      (valOfNat (a / b),
        (valOfNat a).bitLen + (valOfNat b).bitLen + (valOfNat a).bitLen * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  exact Prod.ext (congrArg Val.int (by omega)) rfl

lemma evalExpr_div_const_nat (env : ℕ → Val) (rA : ℕ) (c : ℕ) {a : ℕ}
    (hA : env rA = valOfNat a) :
    evalExpr env (.div (.var rA) (.const (c : ℤ))) =
      (valOfNat (a / c),
        (valOfNat a).bitLen + (valOfNat c).bitLen + (valOfNat a).bitLen * (valOfNat c).bitLen) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
  exact Prod.ext (congrArg Val.int (by omega)) rfl

lemma evalExpr_mod_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    evalExpr env (.mod (.var rA) (.var rB)) =
      (valOfNat (a % b),
        (valOfNat a).bitLen + (valOfNat b).bitLen + (valOfNat a).bitLen * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  exact Prod.ext (congrArg Val.int (by omega)) rfl

lemma evalExpr_mod_const_nat (env : ℕ → Val) (rA : ℕ) (c : ℕ) {a : ℕ}
    (hA : env rA = valOfNat a) :
    evalExpr env (.mod (.var rA) (.const (c : ℤ))) =
      (valOfNat (a % c),
        (valOfNat a).bitLen + (valOfNat c).bitLen + (valOfNat a).bitLen * (valOfNat c).bitLen) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast]
  exact Prod.ext (congrArg Val.int (by omega)) rfl

lemma evalExpr_shiftL_const_nat (env : ℕ → Val) (rA : ℕ) (k : ℕ) {a : ℕ}
    (hA : env rA = valOfNat a) :
    evalExpr env (.shiftL (.var rA) (.const (k : ℤ))) =
      (valOfNat (a * 2 ^ k), 2 * (valOfNat a).bitLen + (valOfNat k).bitLen + k + 1) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.toNat_natCast]
  exact Prod.ext (congrArg Val.int (by push_cast; rfl)) (by omega)

lemma evalExpr_le_nat (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    (evalExpr env (.le (.var rA) (.var rB))).1.toBool = decide (a ≤ b) ∧
    (evalExpr env (.le (.var rA) (.var rB))).2 =
      2 * (valOfNat a).bitLen + 2 * (valOfNat b).bitLen := by
  simp only [evalExpr, hA, hB, valOfNat]
  have hle : ((a : ℤ) ≤ (b : ℤ)) ↔ a ≤ b := by omega
  refine ⟨?_, by omega⟩
  split_ifs with h
  · simp [hle.mp h]
  · simp [show ¬ a ≤ b from fun h' => h (hle.mpr h')]

lemma evalExpr_le_int_val (env : ℕ → Val) (rA rB : ℕ) {a b : ℤ}
    (hA : env rA = valOfInt a) (hB : env rB = valOfInt b) :
    evalExpr env (.le (.var rA) (.var rB)) =
      (valOfNat (if a ≤ b then 1 else 0), 2 * (valOfInt a).bitLen + 2 * (valOfInt b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfInt, valOfNat]
  refine Prod.ext ?_ (by omega)
  split_ifs <;> rfl

lemma evalExpr_eq_nat_val (env : ℕ → Val) (rA rB : ℕ) {a b : ℕ}
    (hA : env rA = valOfNat a) (hB : env rB = valOfNat b) :
    evalExpr env (.eq (.var rA) (.var rB)) =
      (valOfNat (if a = b then 1 else 0), 2 * (valOfNat a).bitLen + 2 * (valOfNat b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfNat]
  refine Prod.ext ?_ (by omega)
  by_cases hab : a = b
  · subst hab; simp
  · have hne : Val.int (a : ℤ) ≠ Val.int (b : ℤ) := fun h => hab (Int.ofNat.inj (Val.int.inj h))
    simp [hab, hne]

lemma evalExpr_sub_int (env : ℕ → Val) (rA rB : ℕ) {a b : ℤ}
    (hA : env rA = valOfInt a) (hB : env rB = valOfInt b) :
    evalExpr env (.sub (.var rA) (.var rB)) =
      (valOfInt (a - b), 2 * (valOfInt a).bitLen + 2 * (valOfInt b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfInt]
  exact Prod.ext rfl (by omega)

lemma evalExpr_mul_int (env : ℕ → Val) (rA rB : ℕ) {a b : ℤ}
    (hA : env rA = valOfInt a) (hB : env rB = valOfInt b) :
    evalExpr env (.mul (.var rA) (.var rB)) =
      (valOfInt (a * b),
        (valOfInt a).bitLen + (valOfInt b).bitLen + (valOfInt a).bitLen * (valOfInt b).bitLen) := by
  simp only [evalExpr, hA, hB, valOfInt]

lemma evalExpr_mul_const_int (env : ℕ → Val) (rA : ℕ) (c : ℤ) {a : ℤ}
    (hA : env rA = valOfInt a) :
    evalExpr env (.mul (.var rA) (.const c)) =
      (valOfInt (a * c),
        (valOfInt a).bitLen + (valOfInt c).bitLen + (valOfInt a).bitLen * (valOfInt c).bitLen) := by
  simp only [evalExpr, hA, valOfInt, Val.bitLen_int]

lemma evalExpr_zero_sub_nat (env : ℕ → Val) (rA : ℕ) {a : ℕ} (hA : env rA = valOfNat a) :
    evalExpr env (.sub (.const 0) (.var rA)) =
      (valOfInt (-(a : ℤ)), 4 + 2 * (valOfNat a).bitLen) := by
  simp only [evalExpr, hA, valOfNat, valOfInt, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero,
    zero_sub]
  exact Prod.ext rfl (by omega)

lemma evalExpr_get_const (env : ℕ → Val) (rA : ℕ) (i : ℕ) {xs : List Val}
    (hA : env rA = .arr xs) :
    evalExpr env (.get (.var rA) (.const (i : ℤ))) =
      (xs.getD i (.int 0), 2 * (Val.arr xs).bitLen + 2 * (valOfNat i).bitLen) := by
  simp only [evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_natCast, Int.toNat_natCast]
  exact Prod.ext rfl (by omega)

lemma evalExpr_get_zero' (env : ℕ → Val) (rA : ℕ) {xs : List Val}
    (hA : env rA = .arr xs) :
    evalExpr env (.get (.var rA) (.const 0)) =
      (xs.getD 0 (.int 0), 2 * (Val.arr xs).bitLen + 2 * (valOfNat 0).bitLen) := by
  simpa only [Nat.cast_zero] using evalExpr_get_const env rA 0 hA

lemma evalExpr_get_one' (env : ℕ → Val) (rA : ℕ) {xs : List Val}
    (hA : env rA = .arr xs) :
    evalExpr env (.get (.var rA) (.const 1)) =
      (xs.getD 1 (.int 0), 2 * (Val.arr xs).bitLen + 2 * (valOfNat 1).bitLen) := by
  simpa only [Nat.cast_one] using evalExpr_get_const env rA 1 hA

lemma evalExpr_eEq0_nat (env : ℕ → Val) (rA : ℕ) {a : ℕ} (hA : env rA = valOfNat a) :
    (evalExpr env (eEq0 (.var rA))).1.toBool = decide (a = 0) ∧
    (evalExpr env (eEq0 (.var rA))).2 = 2 * (valOfNat a).bitLen + 4 := by
  simp only [eEq0, evalExpr, hA, valOfNat, Val.bitLen_int, Int.natAbs_zero, Nat.size_zero]
  have heq : (Val.int (a : ℤ) = Val.int 0) ↔ a = 0 := by
    constructor
    · intro h; injection h with hz; omega
    · intro h; subst h; rfl
  refine ⟨?_, by omega⟩
  split_ifs with h
  · simp [heq.mp h]
  · simp [show a ≠ 0 from fun h' => h (heq.mpr h')]

/-- Coarse polynomial absorption: `A * (n + 2)^d ≤ polyBd (A + d) n`. -/
lemma mul_polyBd_le_polyBd (A d n : ℕ) : A * polyBd d n ≤ polyBd (A + d) n := by
  unfold polyBd
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc A ≤ 2 ^ A := Nat.lt_two_pow_self.le
    _ ≤ (n + 2) ^ A := Nat.pow_le_pow_left (by omega) A

/-- Length of `classEdges C a R (greedyColorLeft C a R) k` is at most `R` when `0 < C` and
`R ≤ C ^ a`. -/
lemma classEdges_length_le {C a R : ℕ} (hC : 0 < C) (hR : R ≤ C ^ a) (k : ℕ) :
    (classEdges C a R (greedyColorLeft C a R) k).length ≤ R := by
  have hnd_e : (classEdges C a R (greedyColorLeft C a R) k).Nodup :=
    nodup_classEdges C a R _ k
  have hnd_fst : ((classEdges C a R (greedyColorLeft C a R) k).map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd_e]
    intro e₁ h₁ e₂ h₂ hfst
    by_contra hne
    exact (classEdges_matching hC hR k h₁ h₂ hne).1 hfst
  have hcard : ((classEdges C a R (greedyColorLeft C a R) k).map Prod.fst).length ≤
      Fintype.card (Fin R) := by
    rw [← List.toFinset_card_of_nodup hnd_fst]
    exact Finset.card_le_univ _
  simpa using hcard

/-- For rational `0 < θ < 1` the base satisfies `48 ≤ baseC θ`. -/
lemma fortyEight_le_baseC {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : 48 ≤ baseC θ := by
  have hnum := xiNum_pos hθ0
  have hlt := xiNum_lt_den hθ0 hθ1
  have hdiv : 6 ≤ 6 * xiDen θ / xiNum θ + 1 := by
    unfold xiDen
    have hmul : 6 * xiNum θ ≤ 6 * (4 * θ.den) := by omega
    have hq := Nat.le_div_iff_mul_le hnum |>.mpr hmul
    omega
  unfold baseC
  calc 48 ≤ 2 ^ 6 := by decide
    _ ≤ 2 ^ (6 * xiDen θ / xiNum θ + 1) := Nat.pow_le_pow_right (by decide) hdiv

lemma numCls_le_sq {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (a : ℕ) :
    (2 * baseC θ) ^ a * 24 ^ a ≤ (baseC θ ^ a) ^ 2 := by
  have h48 := fortyEight_le_baseC hθ0 hθ1
  have hbase : 2 * baseC θ * 24 ≤ baseC θ * baseC θ := by
    have : 2 * baseC θ * 24 = 48 * baseC θ := by ring
    rw [this]; exact Nat.mul_le_mul_right _ h48
  calc (2 * baseC θ) ^ a * 24 ^ a
      = (2 * baseC θ * 24) ^ a := (mul_pow _ _ a).symm
    _ ≤ (baseC θ * baseC θ) ^ a := Nat.pow_le_pow_left hbase a
    _ = (baseC θ ^ a) ^ 2 := by rw [← sq, ← pow_mul, mul_comm, pow_mul]

/-- Every block in `allBlocks C a R B h` has exact length `h` when `0 < h`. -/
lemma allBlocks_block_len {C a R B h : ℕ} (hh : 0 < h) {blk : List (Fin R × Fin R)}
    (hblk : blk ∈ allBlocks C a R B h) : blk.length = h := by
  simp only [allBlocks, List.mem_flatMap, List.mem_range] at hblk
  obtain ⟨_, _, _, _, hmem⟩ := hblk
  exact chunkFull_block_length hh _ hmem

/-- When `M ≤ (allBlocks C a R B h).length`, encoding `(allBlocks C a R B h).take M` as a nested
list of edges coincides with `valOfFinVec (valOfFinVec valOfEdge) (bankOfBlocks ...)`. -/
lemma valOfList_take_allBlocks_eq_bankOfBlocks {C a R B M h : ℕ} (hR0 : 0 < R) (hh : 0 < h)
    (hM : M ≤ (allBlocks C a R B h).length) :
    valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M) =
      valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row)
        (bankOfBlocks C a R B M h hR0) := by
  simp only [valOfFinVec, valOfList]
  congr 1
  refine List.ext_getElem (by simp [hM]) fun i hi₁ hi₂ => ?_
  have hiM : i < M := by simp at hi₂; exact hi₂
  have hiL : i < (allBlocks C a R B h).length := lt_of_lt_of_le hiM hM
  simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
  congr 1
  have hblen : ((allBlocks C a R B h)[i]'hiL).length = h :=
    allBlocks_block_len hh (List.getElem_mem hiL)
  refine List.ext_getElem (by simp [hblen]) fun j hj₁ hj₂ => ?_
  have hjh : j < h := by simp at hj₂; exact hj₂
  have hjL : j < ((allBlocks C a R B h)[i]'hiL).length := by omega
  simp only [List.getElem_ofFn, bankOfBlocks,
    List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hjL]

end Helpers

/-! ## Section 4: Parameter subroutines (`progPowReg`, `progSqrt`, `progChooseR/A/K`) -/

section ParamProgs

/-- Compute `(env rBase) ^ (env rExp)` into `rOut` using `base` as loop counter. -/
def progPowReg (rBase rExp rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .const 1), (base, .const 0)])
    (.while (eLt (.var base) (.var rExp))
      (seqAssigns [(rOut, .mul (.var rOut) (.var rBase)),
                   (base, .add (.var base) (.const 1))]))

lemma progPowReg_mods (rBase rExp rOut base : ℕ) :
    (progPowReg rBase rExp rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 1)) := by
  intro r hr
  simp only [progPowReg, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progPowReg_spec (rBase rExp rOut base : ℕ)
    (hB : rBase < base) (hE : rExp < base) (hOut : rOut < base)
    (hOutB : rOut ≠ rBase) (hOutE : rOut ≠ rExp) (x e : ℕ) :
    DetSpec (progPowReg rBase rExp rOut base)
      (fun env => env rBase = valOfNat x ∧ env rExp = valOfNat e)
      (fun _ env' => env' rOut = valOfNat (x ^ e))
      (fun _ => (e + 1) * (4 * (e * x.size + 4) * (x.size + 3) + 8 * e.size + 40)) := by
  set Sx := x.size + 2
  set Sp := e * x.size + 3
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rBase = valOfNat x ∧ env rExp = valOfNat e ∧
    ∃ i ≤ e, env base = valOfNat i ∧ env rOut = valOfNat (x ^ i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => e - i
    | none => 0
  have hStep : ∀ env i, env rBase = valOfNat x → env base = valOfNat i →
      env rOut = valOfNat (x ^ i) →
      evalAssigns env
        [(rOut, .mul (.var rOut) (.var rBase)), (base, .add (.var base) (.const 1))] =
      (envSet (envSet env rOut (valOfNat (x ^ (i + 1)))) base (valOfNat (i + 1)),
       1 + ((valOfNat (x ^ i)).bitLen + (valOfNat x).bitLen +
            (valOfNat (x ^ i)).bitLen * (valOfNat x).bitLen) +
         (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hLB hI hO
    have hm := evalExpr_mul_nat env rOut rBase hO hLB
    rw [← pow_succ] at hm
    have ha := evalExpr_add_one (envSet env rOut (valOfNat (x ^ (i + 1)))) base
      (by rw [envSet_ne _ (by omega : base ≠ rOut), hI])
    rw [evalAssigns_cons_eq hm, evalAssigns_singleton_eq ha]
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rExp))
    (seqAssigns [(rOut, .mul (.var rOut) (.var rBase)), (base, .add (.var base) (.const 1))])
    Inv V
    (fun env => (evalAssigns env
      [(rOut, .mul (.var rOut) (.var rBase)), (base, .add (.var base) (.const 1))]).2)
    (4 * (e * x.size + 4) * (x.size + 3) + 8 * e.size + 32)
    (5 * e.size + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLB, hLE, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < e := by
        rw [(evalExpr_eLt_nat env base rExp hI hLE).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStep env i hLB hI hO]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rBase ≠ base), envSet_ne _ hOutB.symm, hLB],
        by simp [envSet_ne _ (by omega : rExp ≠ base), envSet_ne _ hOutE.symm, hLE],
        i + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLB, hLE, i, hi, hI, hO⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rExp hI hLE hi
      have hsi := nat_size_mono' hi
      have hsp : (x ^ i).size ≤ e * x.size + 1 :=
        le_trans (nat_size_pow_le x i) (by have := Nat.mul_le_mul_right x.size hi; omega)
      rw [hStep env i hLB hI hO]
      simp only [bitLen_valOfNat]
      have hmul : ((x ^ i).size + 2) * (x.size + 2) ≤ (e * x.size + 4) * (x.size + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1 : (x ^ i).size + 2 ≤ (e * x.size + 4) * (x.size + 3) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : x.size + 2 ≤ (e * x.size + 4) * (x.size + 3) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith)
    (by
      rintro env ⟨_, hLE, i, hi, hI, _⟩ _
      exact evalExpr_eLt_nat_cost_le env base rExp hI hLE hi)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .const 1), (base, .const 0)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLB, hLE⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_one env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rBase ≠ base), envSet_ne _ hOutB.symm, hLB],
      by simp [envSet_ne _ (by omega : rExp ≠ base), envSet_ne _ hOutE.symm, hLE],
      0, Nat.zero_le e, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, hLE, i, hi, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < e := by
      rw [(evalExpr_eLt_nat env₂ base rExp hI hLE).1] at hcond
      exact of_decide_eq_false hcond
    have hie : i = e := by omega
    subst hie; exact hO
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_one env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    rw [Nat.add_mul, one_mul]
    have hle : e * (4 * (e * x.size + 4) * (x.size + 3) + 8 * e.size + 32) ≤
        e * (4 * (e * x.size + 4) * (x.size + 3) + 8 * e.size + 40) :=
      Nat.mul_le_mul_left e (by omega)
    omega

/-- Compute `Nat.sqrt (env rN)` into `rOut` by linear scan using `base, base + 1`. -/
def progSqrt (rN rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .const 0), (base, .const 1)])
    (.while (.le (.var base) (.var rN))
      (seqAssigns
        [(rOut, .add (.var rOut) (.const 1)),
         (base + 1, .add (.var rOut) (.const 1)),
         (base, .mul (.var (base + 1)) (.var (base + 1)))]))

lemma progSqrt_mods (rN rOut base : ℕ) :
    (progSqrt rN rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 2)) := by
  intro r hr
  simp only [progSqrt, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progSqrt_spec (rN rOut base : ℕ)
    (hN : rN < base) (hOut : rOut < base) (hOutN : rOut ≠ rN) (N : ℕ) :
    DetSpec (progSqrt rN rOut base)
      (fun env => env rN = valOfNat N)
      (fun _ env' => env' rOut = valOfNat (Nat.sqrt N))
      (fun _ => (N + 2) * (20 * (N.size + 4) ^ 2 + 40)) := by
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rN = valOfNat N ∧
    ∃ s ≤ Nat.sqrt N, env rOut = valOfNat s ∧ env base = valOfNat ((s + 1) * (s + 1))
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rOut) with
    | some s => Nat.sqrt N - s
    | none => 0
  have hStep : ∀ env s, env rOut = valOfNat s →
      evalAssigns env
        [(rOut, .add (.var rOut) (.const 1)),
         (base + 1, .add (.var rOut) (.const 1)),
         (base, .mul (.var (base + 1)) (.var (base + 1)))] =
      (envSet (envSet (envSet env rOut (valOfNat (s + 1))) (base + 1) (valOfNat (s + 2)))
         base (valOfNat ((s + 2) * (s + 2))),
       2 + (2 * (valOfNat s).bitLen + 6) + (2 * (valOfNat (s + 1)).bitLen + 6) +
         (2 * (valOfNat (s + 2)).bitLen + (valOfNat (s + 2)).bitLen * (valOfNat (s + 2)).bitLen)) := by
    intro env s hO
    have ha1 := evalExpr_add_one env rOut hO
    have ha2 := evalExpr_add_one (envSet env rOut (valOfNat (s + 1))) rOut (i := s + 1) (by simp)
    have hm := evalExpr_mul_nat
      (envSet (envSet env rOut (valOfNat (s + 1))) (base + 1) (valOfNat (s + 2)))
      (base + 1) (base + 1) (a := s + 2) (b := s + 2) (by simp) (by simp)
    rw [evalAssigns_cons_eq ha1, evalAssigns_cons_eq ha2, evalAssigns_singleton_eq hm]
    exact Prod.ext rfl (by omega)
  have hLoop := detSpec_while_uniform (.le (.var base) (.var rN))
    (seqAssigns
      [(rOut, .add (.var rOut) (.const 1)),
       (base + 1, .add (.var rOut) (.const 1)),
       (base, .mul (.var (base + 1)) (.var (base + 1)))])
    Inv V
    (fun env => (evalAssigns env
      [(rOut, .add (.var rOut) (.const 1)),
       (base + 1, .add (.var rOut) (.const 1)),
       (base, .mul (.var (base + 1)) (.var (base + 1)))]).2)
    (20 * (N.size + 4) ^ 2 + 30)
    (6 * (N.size + 4) + 12)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLN, s, hs, hO, hSq⟩, hcond⟩ rfl _
      have hle : (s + 1) * (s + 1) ≤ N := by
        rw [(evalExpr_le_nat env base rN hSq hLN).1] at hcond
        exact of_decide_eq_true hcond
      have hs1 : s + 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hle
      rw [hStep env s hO]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rN ≠ base),
            envSet_ne _ (by omega : rN ≠ base + 1), envSet_ne _ hOutN.symm, hLN],
          s + 1, hs1,
          by simp [envSet_ne _ (by omega : rOut ≠ base),
            envSet_ne _ (by omega : rOut ≠ base + 1)],
          by simp⟩, ?_⟩
      simp only [V, envSet_ne _ (by omega : rOut ≠ base),
        envSet_ne _ (by omega : rOut ≠ base + 1), envSet_self, hO, natOfVal_valOfNat]
      omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLN, s, hs, hO, hSq⟩ hcond
      have hle : (s + 1) * (s + 1) ≤ N := by
        rw [(evalExpr_le_nat env base rN hSq hLN).1] at hcond
        exact of_decide_eq_true hcond
      have hsN : s ≤ N := le_trans hs (Nat.sqrt_le_self N)
      have hs0 : s.size ≤ N.size := nat_size_mono' hsN
      have hs1 : (s + 1).size ≤ N.size + 1 := le_trans (nat_size_succ_le s) (by omega)
      have hs2 : (s + 2).size ≤ N.size + 2 := le_trans (nat_size_succ_le (s + 1)) (by omega)
      have hsq : ((s + 1) * (s + 1)).size ≤ N.size := nat_size_mono' hle
      rw [(evalExpr_le_nat env base rN hSq hLN).2, hStep env s hO]
      simp only [bitLen_valOfNat]
      have hmul : ((s + 2).size + 2) * ((s + 2).size + 2) ≤ (N.size + 4) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : N.size + 4 ≤ (N.size + 4) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      nlinarith)
    (by
      rintro env ⟨hLN, s, hs, _, hSq⟩ _
      have hsN : s ≤ N := le_trans hs (Nat.sqrt_le_self N)
      have hs1 : (s + 1).size ≤ N.size + 1 :=
        le_trans (nat_size_succ_le s) (by have := nat_size_mono' hsN; omega)
      have hsq : ((s + 1) * (s + 1)).size ≤ 2 * (N.size + 1) := by
        have := nat_size_mul_le' (s + 1) (s + 1); omega
      rw [(evalExpr_le_nat env base rN hSq hLN).2]
      simp only [bitLen_valOfNat]
      omega)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .const 0), (base, .const 1)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ hLN rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_one _)]
    exact ⟨by simp [envSet_ne _ (by omega : rN ≠ base), envSet_ne _ hOutN.symm, hLN],
      0, Nat.zero_le _, by simp [envSet_ne _ (by omega : rOut ≠ base)], by simp⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLN, s, hs, hO, hSq⟩, hcond⟩ _ _
    have hgt : N < (s + 1) * (s + 1) := by
      rw [(evalExpr_le_nat env₂ base rN hSq hLN).1] at hcond
      have := of_decide_eq_false hcond; omega
    have hlt : Nat.sqrt N < s + 1 := Nat.sqrt_lt'.mpr (by rw [sq]; exact hgt)
    have heq : s = Nat.sqrt N := by omega
    subst heq; exact hO
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_one _)]
    simp only [V, envSet_ne _ (by omega : rOut ≠ base), envSet_self, natOfVal_valOfNat,
      Nat.sub_zero]
    have hsqN : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    have hlin : N.size + 4 ≤ (N.size + 4) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

/-- Compute `chooseR qγ M h` into `rOut` for fixed compile-time constant `qγ ≥ 4`.
Modifies `rOut` and `base .. base + 8`. -/
def progChooseR (qγ : ℕ) (rM rH rOut base : ℕ) : DetProg :=
  .seq (.assign base (.mul (.var rM) (.var rH)))
    (.seq (progSqrt base (base + 1) (base + 7))
      (.seq (seqAssigns
        [(base + 2, .add (.var (base + 1)) (.const 1)),
         (base + 6, .const ((qγ - 1 : ℕ) : ℤ))])
        (.seq (progPowReg (base + 2) (base + 6) (base + 3) (base + 7))
          (.seq (seqAssigns
            [(base + 4, .const 0),
             (base + 5, .const 0),
             (base + 6, .const (qγ : ℤ))])
            (.seq (.while (eLt (.var (base + 5)) (.var (base + 3)))
              (.seq (.assign (base + 4) (.add (.var (base + 4)) (.const 1)))
                (progPowReg (base + 4) (base + 6) (base + 5) (base + 7))))
              (.assign rOut (.add (.var (base + 2)) (.var (base + 4)))))))))

lemma progChooseR_mods (qγ rM rH rOut base : ℕ) :
    (progChooseR qγ rM rH rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 9)) := by
  intro r hr
  simp only [progChooseR, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with rfl | h
  · right; omega
  rcases h with h1 | h
  · have := progSqrt_mods base (base + 1) (base + 7) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
  rcases h with (rfl | rfl) | h
  · right; omega
  · right; omega
  rcases h with h2 | h
  · have := progPowReg_mods (base + 2) (base + 6) (base + 3) (base + 7) h2
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
  rcases h with (rfl | rfl | rfl) | h
  · right; omega
  · right; omega
  · right; omega
  rcases h with h3 | rfl
  · rcases h3 with rfl | h4
    · right; omega
    · have := progPowReg_mods (base + 4) (base + 6) (base + 5) (base + 7) h4
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
  · left; rfl

theorem progChooseR_spec (qγ rM rH rOut base : ℕ) (hqγ : 4 ≤ qγ)
    (_ : rM < base) (_ : rH < base) (_ : rOut < base)
    {M h : ℕ} (hMpos : 0 < M) (hHpos : 0 < h) :
    DetSpec (progChooseR qγ rM rH rOut base)
      (fun env => env rM = valOfNat M ∧ env rH = valOfNat h)
      (fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
      (fun _ => 200 * (qγ + 2) ^ 2 * (M * h + 3) * ((M * h).size + 5) ^ 2) := by
  set N := M * h
  set qLo := Nat.sqrt N
  set q1 := qLo + 1
  set target := q1 ^ (qγ - 1)
  set p := fun d : ℕ => decide (target ≤ d ^ qγ)
  set dR := leastLe q1 p
  have hex : ∃ d ≤ q1, p d = true :=
    ⟨q1, le_rfl, by simp only [p, target, decide_eq_true_eq]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)⟩
  obtain ⟨hdR_ge, hdR_min⟩ := leastLe_spec q1 p hex
  change p dR = true at hdR_ge
  change ∀ k < dR, p k = false at hdR_min
  have hdR_le : dR ≤ q1 := leastLe_le q1 p
  have hqLo_le : qLo ≤ N := Nat.sqrt_le_self N
  have hq1_sz : q1.size ≤ N.size + 1 :=
    le_trans (nat_size_succ_le qLo) (by have := nat_size_mono' hqLo_le; omega)
  have htgt_sz : target.size ≤ qγ * (N.size + 1) + 1 :=
    le_trans (nat_size_pow_le q1 (qγ - 1)) (by
      have := Nat.mul_le_mul (Nat.sub_le qγ 1) hq1_sz; omega)
  have hqγ_sz : qγ.size ≤ qγ := nat_size_le_self' qγ
  -- Inner d-search while loop
  set Inv : (ℕ → Val) → Prop := fun env =>
    env (base + 2) = valOfNat q1 ∧
    env (base + 3) = valOfNat target ∧
    env (base + 6) = valOfNat qγ ∧
    ∃ d ≤ dR, env (base + 4) = valOfNat d ∧ env (base + 5) = valOfNat (d ^ qγ)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 4)) with
    | some d => dR - d
    | none => 0
  have hBody : DetSpec
      (.seq (.assign (base + 4) (.add (.var (base + 4)) (.const 1)))
        (progPowReg (base + 4) (base + 6) (base + 5) (base + 7)))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var (base + 5)) (.var (base + 3)))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 20 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) := by
    intro env ⟨⟨hQ1, hTgt, hQg, d, hd, hD, hDP⟩, hcond⟩
    have hlt_pow : d ^ qγ < target := by
      rw [(evalExpr_eLt_nat env (base + 5) (base + 3) hDP hTgt).1] at hcond
      exact of_decide_eq_true hcond
    have hd_lt : d < dR := by
      by_contra hge
      have hdeq : d = dR := by omega
      subst hdeq
      simp only [p, decide_eq_true_eq] at hdR_ge
      omega
    have h1 := detSpec_assign (base + 4) (.add (.var (base + 4)) (.const 1)) (fun e => e = env)
    have h2 := progPowReg_spec (base + 4) (base + 6) (base + 5) (base + 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) (d + 1) qγ
    have hseq := detSpec_seq h1 h2
      (Post := fun _ env' => Inv env' ∧ V env' < V env)
      (B := fun _ => 20 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2)
      (by
        rintro env' env₁ hEq rfl _
        subst hEq
        rw [evalExpr_add_one env' (base + 4) hD]
        exact ⟨by simp, by simp [hQg]⟩)
      (by
        rintro env' env₁ env₂ hEq rfl hP₂ _ hfr₂
        subst hEq
        rw [evalExpr_add_one env' (base + 4) hD] at hfr₂
        have hfr := fun r (hr1 : r ≠ base + 5) (hr2 : r < base + 7) =>
          frame_of_mods_Ico (progPowReg_mods (base + 4) (base + 6) (base + 5) (base + 7)) hfr₂ r hr1 hr2
        refine ⟨⟨by rw [hfr (base + 2) (by omega) (by omega),
            envSet_ne _ (by omega : base + 2 ≠ base + 4), hQ1],
          by rw [hfr (base + 3) (by omega) (by omega),
            envSet_ne _ (by omega : base + 3 ≠ base + 4), hTgt],
          by rw [hfr (base + 6) (by omega) (by omega),
            envSet_ne _ (by omega : base + 6 ≠ base + 4), hQg],
          d + 1, by omega,
          by rw [hfr (base + 4) (by omega) (by omega), envSet_self], hP₂⟩, ?_⟩
        simp only [V, hfr (base + 4) (by omega) (by omega), envSet_self, hD, natOfVal_valOfNat]
        omega)
      (by
        rintro env' env₁ hEq _ _
        subst hEq
        rw [evalExpr_add_one env' (base + 4) hD]
        simp only [bitLen_valOfNat]
        have hd1_sz : (d + 1).size ≤ N.size + 1 :=
          le_trans (nat_size_mono' (le_trans (by omega : d + 1 ≤ dR) hdR_le)) hq1_sz
        have hd_sz : d.size ≤ N.size + 1 := le_trans (nat_size_mono' (by omega : d ≤ d + 1)) hd1_sz
        have hmul : (qγ * (d + 1).size + 4) * ((d + 1).size + 3) ≤
            (qγ + 2) * (N.size + 5) ^ 2 := by
          have hA : qγ * (d + 1).size + 4 ≤ (qγ + 2) * (N.size + 5) := by
            have := Nat.mul_le_mul_left qγ hd1_sz
            nlinarith only [this, hqγ]
          calc (qγ * (d + 1).size + 4) * ((d + 1).size + 3)
              ≤ ((qγ + 2) * (N.size + 5)) * (N.size + 5) := Nat.mul_le_mul hA (by omega)
            _ = (qγ + 2) * (N.size + 5) ^ 2 := by ring
        have h1 : 4 * (qγ * (d + 1).size + 4) * ((d + 1).size + 3) + 8 * qγ.size + 40 ≤
            16 * (qγ + 2) * (N.size + 5) ^ 2 := by
          have h25 : 25 ≤ (N.size + 5) ^ 2 := by clear * -; ring_nf; omega
          have hq : qγ + 2 ≤ (qγ + 2) * (N.size + 5) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
          nlinarith only [hmul, h25, hq, hqγ_sz, hqγ]
        have h2 : (qγ + 1) * (4 * (qγ * (d + 1).size + 4) * ((d + 1).size + 3) + 8 * qγ.size + 40) ≤
            16 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by
          calc (qγ + 1) * (4 * (qγ * (d + 1).size + 4) * ((d + 1).size + 3) + 8 * qγ.size + 40)
              ≤ (qγ + 2) * (16 * (qγ + 2) * (N.size + 5) ^ 2) := Nat.mul_le_mul (by omega) h1
            _ = 16 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by ring
        have h3 : 1 + (2 * (d.size + 2) + 6) ≤ 4 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by
          have hQ : 4 ≤ (qγ + 2) ^ 2 := by nlinarith only [hqγ]
          have hS : N.size + 5 ≤ (N.size + 5) ^ 2 := by clear * -; ring_nf; omega
          nlinarith only [hd_sz, hQ, hS]
        linarith only [h2, h3])
    exact hseq env rfl
  have hLoop := detSpec_while_uniform (eLt (.var (base + 5)) (.var (base + 3))) _ Inv V
    (fun _ => 20 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2)
    (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2)
    (10 * (qγ + 2) * (N.size + 5))
    hBody
    (by
      rintro env ⟨_, hTgt, _, d, hd, _, hDP⟩ hcond
      have hlt_pow : d ^ qγ < target := by
        rw [(evalExpr_eLt_nat env (base + 5) (base + 3) hDP hTgt).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env (base + 5) (base + 3) hDP hTgt (le_of_lt hlt_pow)
      have h1 : 5 * target.size + 17 ≤ 10 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by
        have hQ : qγ + 2 ≤ (qγ + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hS : N.size + 5 ≤ (N.size + 5) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hP : (qγ + 2) * (N.size + 5) ≤ (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := Nat.mul_le_mul hQ hS
        nlinarith only [htgt_sz, hP, hqγ]
      linarith)
    (by
      rintro env ⟨_, hTgt, _, d, hd, _, hDP⟩ _
      have hd_pow_sz : (d ^ qγ).size ≤ qγ * (N.size + 1) + 1 :=
        le_trans (nat_size_pow_le d qγ) (by
          have : d.size ≤ N.size + 1 := le_trans (nat_size_mono' (le_trans hd hdR_le)) hq1_sz
          have := Nat.mul_le_mul_left qγ this; omega)
      have hd1_sz : (d ^ qγ + 1).size ≤ qγ * (N.size + 1) + 2 :=
        le_trans (nat_size_succ_le (d ^ qγ)) (by omega)
      rw [(evalExpr_eLt_nat env (base + 5) (base + 3) hDP hTgt).2]
      nlinarith only [hd_pow_sz, hd1_sz, htgt_sz, hqγ])
  -- Final addition rOut := (base + 2) + (base + 4)
  have hS6 := detSpec_seq hLoop
    (detSpec_assign rOut (.add (.var (base + 2)) (.var (base + 4)))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var (base + 5)) (.var (base + 3)))).1.toBool = false))
    (Post := fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
    (B := fun env => 1 + (V env * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) +
      10 * (qγ + 2) * (N.size + 5)) + (4 * (N.size + 3) + 4))
    (fun _ _ _ hp _ => hp)
    (by
      rintro _ env₁ env₂ _ ⟨⟨hQ1, hTgt, _, d, hd, hD, hDP⟩, hcond⟩ rfl _ _
      have hge : target ≤ d ^ qγ := by
        rw [(evalExpr_eLt_nat env₁ (base + 5) (base + 3) hDP hTgt).1] at hcond
        have := of_decide_eq_false hcond; omega
      have hdeq : d = dR := by
        by_contra hne
        have hlt : d < dR := by omega
        have hf := hdR_min d hlt
        simp only [p, decide_eq_false_iff_not] at hf
        exact hf hge
      subst hdeq
      rw [evalExpr_add_nat env₁ (base + 2) (base + 4) hQ1 hD, envSet_self]
      rfl)
    (by
      rintro _ env₁ _ ⟨⟨hQ1, _, _, d, hd, hD, _⟩, _⟩ _
      rw [evalExpr_add_nat env₁ (base + 2) (base + 4) hQ1 hD]
      have hd_sz : d.size ≤ N.size + 1 := le_trans (nat_size_mono' (le_trans hd hdR_le)) hq1_sz
      simp only [bitLen_valOfNat]; omega)
  -- Init d := 0, dPow := 0, base+6 := qγ
  have hS5 := detSpec_seq
    (detSpec_seqAssigns [(base + 4, .const 0), (base + 5, .const 0), (base + 6, .const (qγ : ℤ))]
      (fun env => env (base + 2) = valOfNat q1 ∧ env (base + 3) = valOfNat target))
    hS6
    (Post := fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
    (B := fun _ => 1 + (qγ.size + 8) +
      (1 + (dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) + 10 * (qγ + 2) * (N.size + 5)) +
        (4 * (N.size + 3) + 4)))
    (by
      rintro env env₁ ⟨hQ1, hTgt⟩ rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env),
        evalAssigns_cons_eq (evalExpr_const_zero _),
        evalAssigns_singleton_eq (evalExpr_const_nat _ qγ)]
      have h0pow : 0 ^ qγ = 0 := zero_pow (by omega)
      exact ⟨by simp [hQ1],
        by simp [hTgt],
        by simp, 0, Nat.zero_le _,
        by simp,
        by rw [h0pow]; simp⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      rintro env env₁ _ rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env),
        evalAssigns_cons_eq (evalExpr_const_zero _),
        evalAssigns_singleton_eq (evalExpr_const_nat _ qγ)]
      simp only [V, envSet_ne _ (by omega : base + 4 ≠ base + 6),
        envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  -- Pow target := q1 ^ (qγ - 1)
  have hPow1 := detSpec_weaken
    (progPowReg_spec (base + 2) (base + 6) (base + 3) (base + 7)
      (by omega) (by omega) (by omega) (by omega) (by omega) q1 (qγ - 1))
    (fun _ h => h) (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
  have hS4 := detSpec_seq hPow1 hS5
    (Post := fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
    (B := fun _ => 1 + (qγ * (4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40)) +
      (1 + (qγ.size + 8) +
        (1 + (dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) + 10 * (qγ + 2) * (N.size + 5)) +
          (4 * (N.size + 3) + 4))))
    (by
      rintro env env₁ ⟨hQ1, _⟩ hTgt hfr
      have hfr' := frame_of_mods_Ico (progPowReg_mods (base + 2) (base + 6) (base + 3) (base + 7)) hfr
      exact ⟨by rw [hfr' (base + 2) (by omega) (by omega), hQ1], hTgt⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (fun _ _ _ _ _ => by simp only [show qγ - 1 + 1 = qγ by omega]; exact le_rfl)
  -- q1 := qLo + 1, base+6 := qγ - 1
  have hS3 := detSpec_seq
    (detSpec_seqAssigns [(base + 2, .add (.var (base + 1)) (.const 1)),
        (base + 6, .const ((qγ - 1 : ℕ) : ℤ))]
      (fun env => env (base + 1) = valOfNat qLo))
    hS4
    (Post := fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
    (B := fun _ => 1 + (1 + (2 * (qLo.size + 2) + 6) + ((qγ - 1).size + 2)) +
      (1 + (qγ * (4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40)) +
        (1 + (qγ.size + 8) +
          (1 + (dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) + 10 * (qγ + 2) * (N.size + 5)) +
            (4 * (N.size + 3) + 4)))))
    (by
      rintro env env₁ hQL rfl _
      rw [evalAssigns_cons_eq (evalExpr_add_one env (base + 1) hQL),
        evalAssigns_singleton_eq (evalExpr_const_nat _ (qγ - 1))]
      exact ⟨by simp [q1], by simp⟩)
    (fun _ _ _ _ _ hp _ _ => hp)
    (by
      rintro env env₁ hQL rfl _
      rw [evalAssigns_cons_eq (evalExpr_add_one env (base + 1) hQL),
        evalAssigns_singleton_eq (evalExpr_const_nat _ (qγ - 1))]
      simp only [bitLen_valOfNat]; omega)
  -- Sqrt
  have hS2 := detSpec_seq
    (progSqrt_spec base (base + 1) (base + 7) (by omega) (by omega) (by omega) N)
    hS3
    (Post := fun _ env' => env' rOut = valOfNat (chooseR qγ M h))
    (B := fun _ => 1 + ((N + 2) * (20 * (N.size + 4) ^ 2 + 40)) +
      (1 + (1 + (2 * (qLo.size + 2) + 6) + ((qγ - 1).size + 2)) +
        (1 + (qγ * (4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40)) +
          (1 + (qγ.size + 8) +
            (1 + (dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) + 10 * (qγ + 2) * (N.size + 5)) +
              (4 * (N.size + 3) + 4))))))
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
  -- Multiply M * h
  refine detSpec_seq (detSpec_assign base (.mul (.var rM) (.var rH)) _) hS2 ?_
    (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ ⟨hLM, hLH⟩ rfl _
    rw [evalExpr_mul_nat env rM rH hLM hLH, envSet_self]
  · rintro env env₁ ⟨hLM, hLH⟩ _ _
    rw [evalExpr_mul_nat env rM rH hLM hLH]
    simp only [bitLen_valOfNat]
    have hMsz : M.size ≤ N.size := nat_size_mono' (Nat.le_mul_of_pos_right M hHpos)
    have hHsz : h.size ≤ N.size := nat_size_mono' (Nat.le_mul_of_pos_left h hMpos)
    have hqLo_sz : qLo.size ≤ N.size := nat_size_mono' hqLo_le
    have hqγ1_sz : (qγ - 1).size ≤ qγ := le_trans (nat_size_le_self' _) (Nat.sub_le _ _)
    have hdR_N : dR ≤ N + 1 := le_trans hdR_le (by omega)
    have hmulMH : (M.size + 2) * (h.size + 2) ≤ (N.size + 5) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hmulP1 : ((qγ - 1) * q1.size + 4) * (q1.size + 3) ≤ (qγ + 2) * (N.size + 5) ^ 2 := by
      have hA : (qγ - 1) * q1.size + 4 ≤ (qγ + 2) * (N.size + 5) := by
        have h1 : (qγ - 1) * q1.size ≤ qγ * (N.size + 1) := Nat.mul_le_mul (Nat.sub_le qγ 1) hq1_sz
        nlinarith only [h1, hqγ]
      calc ((qγ - 1) * q1.size + 4) * (q1.size + 3)
          ≤ ((qγ + 2) * (N.size + 5)) * (N.size + 5) := Nat.mul_le_mul hA (by omega)
        _ = (qγ + 2) * (N.size + 5) ^ 2 := by ring
    have hS : 1 ≤ (N.size + 5) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    have hQ2 : 1 ≤ (qγ + 2) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
    have hB1 : qγ * (4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40) ≤
        20 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by
      have h1 : 4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) ≤ 4 * (qγ + 2) * (N.size + 5) ^ 2 := by
        have := Nat.mul_le_mul_left 4 hmulP1; linarith only [this]
      have h2 : 8 * (qγ - 1).size + 40 ≤ 16 * (qγ + 2) * (N.size + 5) ^ 2 := by
        have hsq : 1 ≤ (N.size + 5) ^ 2 := hS
        have hq : qγ + 2 ≤ (qγ + 2) * (N.size + 5) ^ 2 := Nat.le_mul_of_pos_right _ hsq
        nlinarith only [hqγ1_sz, hq, hqγ]
      have h3 : 4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40 ≤
          20 * (qγ + 2) * (N.size + 5) ^ 2 := by linarith only [h1, h2]
      calc qγ * (4 * ((qγ - 1) * q1.size + 4) * (q1.size + 3) + 8 * (qγ - 1).size + 40)
          ≤ (qγ + 2) * (20 * (qγ + 2) * (N.size + 5) ^ 2) := Nat.mul_le_mul (by omega) h3
        _ = 20 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2 := by ring
    have hB2 : (N + 2) * (20 * (N.size + 4) ^ 2 + 40) ≤
        30 * (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2 := by
      have hsq : (N.size + 4) ^ 2 ≤ (N.size + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h40 : 20 * (N.size + 4) ^ 2 + 40 ≤ 30 * (N.size + 5) ^ 2 := by
        have h25 : 25 ≤ (N.size + 5) ^ 2 := by clear * -; ring_nf; omega
        linarith only [hsq, h25]
      have h30 : (N + 2) * (30 * (N.size + 5) ^ 2) ≤ 30 * (N + 3) * (N.size + 5) ^ 2 := by
        calc (N + 2) * (30 * (N.size + 5) ^ 2) ≤ (N + 3) * (30 * (N.size + 5) ^ 2) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 30 * (N + 3) * (N.size + 5) ^ 2 := by ring
      have hmulQ : 30 * (N + 3) * (N.size + 5) ^ 2 ≤
          30 * (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2 := by
        have : 30 * (N + 3) * (N.size + 5) ^ 2 = 30 * 1 * (N + 3) * (N.size + 5) ^ 2 := by ring
        rw [this]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hQ2))
      exact le_trans (Nat.mul_le_mul_left (N + 2) h40) (le_trans h30 hmulQ)
    have hB3 : dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) ≤
        30 * (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2 := by
      calc dR * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2)
          ≤ (N + 3) * (30 * (qγ + 2) ^ 2 * (N.size + 5) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2 := by ring
    have hUnit : (qγ + 2) ^ 2 * (N.size + 5) ^ 2 ≤ (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2 := by
      have : (qγ + 2) ^ 2 * (N.size + 5) ^ 2 = (qγ + 2) ^ 2 * 1 * (N.size + 5) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hNsz_sq : N.size + 5 ≤ (N.size + 5) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hQ_sq : qγ + 2 ≤ (qγ + 2) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hQS : (qγ + 2) * (N.size + 5) ≤ (qγ + 2) ^ 2 * (N.size + 5) ^ 2 :=
      Nat.mul_le_mul hQ_sq hNsz_sq
    have hS_U : (N.size + 5) ^ 2 ≤ (qγ + 2) ^ 2 * (N.size + 5) ^ 2 :=
      Nat.le_mul_of_pos_left _ hQ2
    have hQ_U : qγ + 2 ≤ (qγ + 2) ^ 2 * (N.size + 5) ^ 2 :=
      le_trans hQ_sq (Nat.le_mul_of_pos_right _ hS)
    linarith only [hB1, hB2, hB3, hUnit, hQS, hS_U, hQ_U, hNsz_sq, hmulMH, hMsz, hHsz,
      hqLo_sz, hqγ1_sz, hqγ_sz, hqγ]

/-- Compute `chooseA C R` into `rOut` (and `C ^ chooseA C R` in `base`) for fixed `C ≥ 2`.
Modifies `rOut` and `base`. -/
def progChooseA (C rR rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .const 0), (base, .const 1)])
    (.while (eLt (.var base) (.var rR))
      (seqAssigns
        [(rOut, .add (.var rOut) (.const 1)),
         (base, .mul (.var base) (.const (C : ℤ)))]))

lemma progChooseA_mods (C rR rOut base : ℕ) :
    (progChooseA C rR rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 1)) := by
  intro r hr
  simp only [progChooseA, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progChooseA_spec (C rR rOut base : ℕ) (hC : 2 ≤ C)
    (hR : rR < base) (hOut : rOut < base) (hOutR : rOut ≠ rR) {R : ℕ} (hR2 : 2 ≤ R) :
    DetSpec (progChooseA C rR rOut base)
      (fun env => env rR = valOfNat R)
      (fun _ env' => env' rOut = valOfNat (chooseA C R))
      (fun _ => (R + 2) * (4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 40)) := by
  set a := chooseA C R
  obtain ⟨ha1, hRCa, hCaCR⟩ := chooseA_bounds hC hR2
  change 1 ≤ a at ha1
  change R ≤ C ^ a at hRCa
  change C ^ a < C * R at hCaCR
  have ha_le : a ≤ R := leastLe_le R _
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rR = valOfNat R ∧
    ∃ i ≤ a, env rOut = valOfNat i ∧ env base = valOfNat (C ^ i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rOut) with
    | some i => a - i
    | none => 0
  have hStep : ∀ env i, env rOut = valOfNat i → env base = valOfNat (C ^ i) →
      evalAssigns env
        [(rOut, .add (.var rOut) (.const 1)), (base, .mul (.var base) (.const (C : ℤ)))] =
      (envSet (envSet env rOut (valOfNat (i + 1))) base (valOfNat (C ^ (i + 1))),
       1 + (2 * (valOfNat i).bitLen + 6) +
         ((valOfNat (C ^ i)).bitLen + (valOfNat C).bitLen +
           (valOfNat (C ^ i)).bitLen * (valOfNat C).bitLen)) := by
    intro env i hI hP
    have ha := evalExpr_add_one env rOut hI
    have hm := evalExpr_mul_const_nat (envSet env rOut (valOfNat (i + 1))) base C
      (by rw [envSet_ne _ (by omega : base ≠ rOut), hP])
    rw [← pow_succ] at hm
    rw [evalAssigns_cons_eq ha, evalAssigns_singleton_eq hm]
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rR)) _ Inv V
    (fun env => (evalAssigns env
      [(rOut, .add (.var rOut) (.const 1)), (base, .mul (.var base) (.const (C : ℤ)))]).2)
    (4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 30)
    (6 * (R.size + C.size) + 25)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLR, i, hi, hI, hP⟩, hcond⟩ rfl _
      have hlt : C ^ i < R := by
        rw [(evalExpr_eLt_nat env base rR hP hLR).1] at hcond
        exact of_decide_eq_true hcond
      have hi_lt : i < a := by
        by_contra hge
        have heq : i = a := by omega
        subst heq; omega
      rw [hStep env i hI hP]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hLR],
        i + 1, by omega, by simp [envSet_ne _ (by omega : rOut ≠ base)], by simp⟩, ?_⟩
      simp only [V, envSet_ne _ (by omega : rOut ≠ base), envSet_self, hI, natOfVal_valOfNat]
      omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLR, i, hi, hI, hP⟩ hcond
      have hlt : C ^ i < R := by
        rw [(evalExpr_eLt_nat env base rR hP hLR).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env base rR hP hLR (le_of_lt hlt)
      have hsi : i.size ≤ R.size := nat_size_mono' (le_trans hi ha_le)
      have hsp : (C ^ i).size ≤ R.size := nat_size_mono' (le_of_lt hlt)
      rw [hStep env i hI hP]
      simp only [bitLen_valOfNat]
      have hmul : ((C ^ i).size + 2) * (C.size + 2) ≤ (R.size + 3) * (C.size + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1 : (C ^ i).size + 2 ≤ (R.size + 3) * (C.size + 3) :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      have h2 : C.size + 2 ≤ (R.size + 3) * (C.size + 3) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      nlinarith)
    (by
      rintro env ⟨hLR, i, hi, _, hP⟩ _
      have hsp : (C ^ i).size ≤ R.size + C.size := by
        have h1 : C ^ i ≤ C ^ a := Nat.pow_le_pow_right (by omega) hi
        have h2 : C ^ i ≤ C * R := le_trans h1 (le_of_lt hCaCR)
        have h3 := nat_size_mul_le' C R
        have h4 := nat_size_mono' h2
        omega
      have hsp1 : (C ^ i + 1).size ≤ R.size + C.size + 1 :=
        le_trans (nat_size_succ_le (C ^ i)) (by omega)
      rw [(evalExpr_eLt_nat env base rR hP hLR).2]
      omega)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .const 0), (base, .const 1)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ hLR rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_one _)]
    exact ⟨by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hLR],
      0, Nat.zero_le a, by simp [envSet_ne _ (by omega : rOut ≠ base)], by simp⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLR, i, hi, hI, hP⟩, hcond⟩ _ _
    have hge : R ≤ C ^ i := by
      rw [(evalExpr_eLt_nat env₂ base rR hP hLR).1] at hcond
      have := of_decide_eq_false hcond; omega
    have hieq : i = a := by
      by_contra hne
      have hlt : i < a := by omega
      have hmin : C ^ i < R := by
        have hex : ∃ n ≤ R, decide (R ≤ C ^ n) = true :=
          ⟨R, le_rfl, by simp [le_trans (Nat.lt_two_pow_self (n := R)).le (Nat.pow_le_pow_left hC R)]⟩
        have hf := (leastLe_spec R (fun n => decide (R ≤ C ^ n)) hex).2 i hlt
        simp only [decide_eq_false_iff_not, not_le] at hf
        exact hf
      omega
    subst hieq; exact hI
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_one _)]
    simp only [V, envSet_ne _ (by omega : rOut ≠ base), envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have h1 : 6 * (R.size + C.size) + 25 + 7 ≤
        4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 40 := by
      have : C.size + 3 ≤ (R.size + 3) * (C.size + 3) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have h2 : a * (4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 30) ≤
        (R + 1) * (4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [show R + 2 = (R + 1) + 1 by omega, Nat.add_mul, one_mul]
    omega

/-- Compute `k = chooseK pξ qξ R` into `rOut` and `B = 2^k` into `rB`.
Modifies `rOut`, `rB`, and `base .. base + 3`. -/
def progChooseK (pξ qξ rR rOut rB base : ℕ) : DetProg :=
  .seq (.assign (base + 2) (.const ((qξ - pξ : ℕ) : ℤ)))
    (.seq (progPowReg rR (base + 2) base (base + 3))
      (.seq (seqAssigns [(rOut, .const 0), (rB, .const 1), (base + 1, .const 1)])
        (.while (eLt (.var (base + 1)) (.var base))
          (seqAssigns
            [(rOut, .add (.var rOut) (.const 1)),
             (rB, .add (.var rB) (.var rB)),
             (base + 1, .shiftL (.var (base + 1)) (.const (qξ : ℤ)))]))))

lemma progChooseK_mods (pξ qξ rR rOut rB base : ℕ) :
    (progChooseK pξ qξ rR rOut rB base).mods ⊆
      insert rOut (insert rB (Finset.Ico base (base + 4))) := by
  intro r hr
  simp only [progChooseK, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with rfl | h
  · right; right; omega
  rcases h with h1 | h
  · have := progPowReg_mods rR (base + 2) base (base + 3) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; right; omega
  rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> omega

theorem progChooseK_spec (pξ qξ rR rOut rB base : ℕ)
    (hp : 0 < pξ) (hpq : pξ < qξ)
    (hR : rR < base) (hOut : rOut < base) (hB : rB < base)
    (hOutB : rOut ≠ rB) {R : ℕ} (hR2 : 2 ≤ R) :
    DetSpec (progChooseK pξ qξ rR rOut rB base)
      (fun env => env rR = valOfNat R)
      (fun _ env' => env' rOut = valOfNat (chooseK pξ qξ R) ∧
        env' rB = valOfNat (2 ^ chooseK pξ qξ R))
      (fun _ => 50 * (qξ + 2) ^ 2 * (R + 2) * (R.size + 4) ^ 2) := by
  set k := chooseK pξ qξ R
  set qSub := qξ - pξ
  set lhs := R ^ qSub
  have hk_le : k ≤ R := leastLe_le R _
  have h2k_le : 2 ^ k ≤ 2 * R := by
    obtain ⟨_, hk_hi⟩ := chooseK_bounds hp hpq hR2
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
    have hpow : (R : ℝ) ^ (1 - (pξ : ℝ) / (qξ : ℝ)) ≤ (R : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by
        have : 0 ≤ (pξ : ℝ) / (qξ : ℝ) := by positivity
        linarith)
    rw [Real.rpow_one] at hpow
    have hreal : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hex : ∃ n ≤ R, decide (lhs ≤ (2 ^ n) ^ qξ) = true := by
    refine ⟨R, le_rfl, ?_⟩
    simp only [lhs, qSub, decide_eq_true_eq]
    calc R ^ (qξ - pξ) ≤ R ^ qξ := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ ≤ (2 ^ R) ^ qξ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := R)).le _
  obtain ⟨hk_ge, hk_min⟩ := leastLe_spec R (fun n => decide (lhs ≤ (2 ^ n) ^ qξ)) hex
  change decide (lhs ≤ (2 ^ k) ^ qξ) = true at hk_ge
  change ∀ j < k, decide (lhs ≤ (2 ^ j) ^ qξ) = false at hk_min
  have hlhs_sz : lhs.size ≤ qξ * R.size + 1 :=
    le_trans (nat_size_pow_le R qSub)
      (by have := Nat.mul_le_mul_right R.size (show qSub ≤ qξ from Nat.sub_le qξ pξ); omega)
  have hqξ_sz : qξ.size ≤ qξ := nat_size_le_self' qξ
  set Inv : (ℕ → Val) → Prop := fun env =>
    env base = valOfNat lhs ∧
    ∃ i ≤ k, env rOut = valOfNat i ∧ env rB = valOfNat (2 ^ i) ∧
      env (base + 1) = valOfNat ((2 ^ i) ^ qξ)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env rOut) with
    | some i => k - i
    | none => 0
  have hStep : ∀ env i, env rOut = valOfNat i → env rB = valOfNat (2 ^ i) →
      env (base + 1) = valOfNat ((2 ^ i) ^ qξ) →
      evalAssigns env
        [(rOut, .add (.var rOut) (.const 1)),
         (rB, .add (.var rB) (.var rB)),
         (base + 1, .shiftL (.var (base + 1)) (.const (qξ : ℤ)))] =
      (envSet (envSet (envSet env rOut (valOfNat (i + 1))) rB (valOfNat (2 ^ (i + 1))))
         (base + 1) (valOfNat ((2 ^ (i + 1)) ^ qξ)),
       2 + (2 * (valOfNat i).bitLen + 6) + (4 * (valOfNat (2 ^ i)).bitLen) +
         (2 * (valOfNat ((2 ^ i) ^ qξ)).bitLen + (valOfNat qξ).bitLen + qξ + 1)) := by
    intro env i hI h2I hP
    have ha := evalExpr_add_one env rOut hI
    have hb := evalExpr_add_nat (envSet env rOut (valOfNat (i + 1))) rB rB
      (by rw [envSet_ne _ hOutB.symm, h2I]) (by rw [envSet_ne _ hOutB.symm, h2I])
    rw [show 2 ^ i + 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring] at hb
    have hs := evalExpr_shiftL_const_nat
      (envSet (envSet env rOut (valOfNat (i + 1))) rB (valOfNat (2 ^ (i + 1)))) (base + 1) qξ
      (by rw [envSet_ne _ (by omega : base + 1 ≠ rB),
          envSet_ne _ (by omega : base + 1 ≠ rOut), hP])
    rw [show (2 ^ i) ^ qξ * 2 ^ qξ = (2 ^ (i + 1)) ^ qξ by rw [← mul_pow, pow_succ]] at hs
    rw [evalAssigns_cons_eq ha, evalAssigns_cons_eq hb, evalAssigns_singleton_eq hs]
    exact Prod.ext rfl (by omega)
  have hLoop := detSpec_while_uniform (eLt (.var (base + 1)) (.var base)) _ Inv V
    (fun env => (evalAssigns env
      [(rOut, .add (.var rOut) (.const 1)),
       (rB, .add (.var rB) (.var rB)),
       (base + 1, .shiftL (.var (base + 1)) (.const (qξ : ℤ)))]).2)
    (20 * (qξ + 2) * (R.size + 4) + 60)
    (12 * (qξ + 2) * (R.size + 4) + 30)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hL, i, hi, hI, h2I, hP⟩, hcond⟩ rfl _
      have hlt : (2 ^ i) ^ qξ < lhs := by
        rw [(evalExpr_eLt_nat env (base + 1) base hP hL).1] at hcond
        exact of_decide_eq_true hcond
      have hi_lt : i < k := by
        by_contra hge
        have heq : i = k := by omega
        subst heq
        simp only [decide_eq_true_eq] at hk_ge
        omega
      rw [hStep env i hI h2I hP]
      refine ⟨⟨by simp [envSet_ne _ (by omega : base ≠ rB), envSet_ne _ (by omega : base ≠ rOut), hL],
          i + 1, by omega,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ hOutB],
          by simp [envSet_ne _ (by omega : rB ≠ base + 1)], by simp⟩, ?_⟩
      simp only [V, envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ hOutB,
        envSet_self, hI, natOfVal_valOfNat]
      omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hL, i, hi, hI, h2I, hP⟩ hcond
      have hlt : (2 ^ i) ^ qξ < lhs := by
        rw [(evalExpr_eLt_nat env (base + 1) base hP hL).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hP hL (le_of_lt hlt)
      have hsi : i.size ≤ R.size := nat_size_mono' (le_trans hi hk_le)
      have hs2i : (2 ^ i).size ≤ R.size + 2 := by
        have h1 : 2 ^ i ≤ 2 * R := le_trans (Nat.pow_le_pow_right (by decide) hi) h2k_le
        have h2 := nat_size_mono' h1
        have h3 := nat_size_mul_le' 2 R
        have h2sz : (2 : ℕ).size = 2 := by decide
        omega
      have hsp : ((2 ^ i) ^ qξ).size ≤ qξ * R.size + 1 :=
        le_trans (nat_size_mono' (le_of_lt hlt)) hlhs_sz
      rw [hStep env i hI h2I hP]
      simp only [bitLen_valOfNat]
      nlinarith)
    (by
      rintro env ⟨hL, i, hi, _, _, hP⟩ _
      have hs2i : (2 ^ i).size ≤ R.size + 2 := by
        have h1 : 2 ^ i ≤ 2 * R := le_trans (Nat.pow_le_pow_right (by decide) hi) h2k_le
        have h2 := nat_size_mono' h1
        have h3 := nat_size_mul_le' 2 R
        have h2sz : (2 : ℕ).size = 2 := by decide
        omega
      have hsp : ((2 ^ i) ^ qξ).size ≤ qξ * (R.size + 2) + 1 :=
        le_trans (nat_size_pow_le (2 ^ i) qξ) (by have := Nat.mul_le_mul_left qξ hs2i; omega)
      have hsp1 : ((2 ^ i) ^ qξ + 1).size ≤ qξ * (R.size + 2) + 2 :=
        le_trans (nat_size_succ_le _) (by omega)
      rw [(evalExpr_eLt_nat env (base + 1) base hP hL).2]
      nlinarith)
  have hS3 := detSpec_seq
    (detSpec_seqAssigns [(rOut, .const 0), (rB, .const 1), (base + 1, .const 1)]
      (fun env => env base = valOfNat lhs))
    hLoop
    (Post := fun _ env' => env' rOut = valOfNat k ∧ env' rB = valOfNat (2 ^ k))
    (B := fun _ => 1 + 10 + (k * (20 * (qξ + 2) * (R.size + 4) + 60) +
      (12 * (qξ + 2) * (R.size + 4) + 30)))
    (by
      rintro env env₁ hL rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env),
        evalAssigns_cons_eq (evalExpr_const_one _),
        evalAssigns_singleton_eq (evalExpr_const_one _)]
      exact ⟨by simp [envSet_ne _ (by omega : base ≠ rB), envSet_ne _ (by omega : base ≠ rOut), hL],
        0, Nat.zero_le k,
        by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ hOutB],
        by simp [envSet_ne _ (by omega : rB ≠ base + 1)], by simp⟩)
    (by
      rintro env env₁ env₂ _ _ ⟨⟨hL, i, hi, hI, h2I, hP⟩, hcond⟩ _ _
      have hge : lhs ≤ (2 ^ i) ^ qξ := by
        rw [(evalExpr_eLt_nat env₂ (base + 1) base hP hL).1] at hcond
        have := of_decide_eq_false hcond; omega
      have hieq : i = k := by
        by_contra hne
        have hf := hk_min i (by omega)
        simp only [decide_eq_false_iff_not] at hf
        exact hf hge
      subst hieq
      exact ⟨hI, h2I⟩)
    (by
      rintro env env₁ _ rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env),
        evalAssigns_cons_eq (evalExpr_const_one _),
        evalAssigns_singleton_eq (evalExpr_const_one _)]
      simp only [V, envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ hOutB,
        envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      omega)
  have hS2 := detSpec_seq
    (progPowReg_spec rR (base + 2) base (base + 3) (by omega) (by omega) (by omega)
      (by omega) (by omega) R qSub)
    hS3
    (Post := fun _ env' => env' rOut = valOfNat k ∧ env' rB = valOfNat (2 ^ k))
    (B := fun _ => 1 + ((qSub + 1) * (4 * (qSub * R.size + 4) * (R.size + 3) + 8 * qSub.size + 40)) +
      (1 + 10 + (k * (20 * (qξ + 2) * (R.size + 4) + 60) +
        (12 * (qξ + 2) * (R.size + 4) + 30))))
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
  refine detSpec_seq (detSpec_assign (base + 2) (.const (qSub : ℤ)) _) hS2 ?_
    (fun _ _ _ _ _ hp _ _ => hp) ?_
  · rintro env env₁ hLR rfl _
    rw [evalExpr_const_nat env qSub]
    exact ⟨by simp [envSet_ne _ (by omega : rR ≠ base + 2), hLR], by simp⟩
  · rintro env env₁ _ _ _
    rw [evalExpr_const_nat env qSub]
    dsimp only
    have hqSub_le : qSub ≤ qξ := Nat.sub_le qξ pξ
    have hqSub_sz : qSub.size ≤ qξ := le_trans (nat_size_le_self' qSub) hqSub_le
    have hmul1 : (qSub * R.size + 4) * (R.size + 3) ≤ (qξ + 2) * (R.size + 4) ^ 2 := by
      have hA : qSub * R.size + 4 ≤ (qξ + 2) * (R.size + 4) := by
        have := Nat.mul_le_mul_right R.size hqSub_le
        nlinarith only [this]
      calc (qSub * R.size + 4) * (R.size + 3)
          ≤ ((qξ + 2) * (R.size + 4)) * (R.size + 4) := Nat.mul_le_mul hA (by omega)
        _ = (qξ + 2) * (R.size + 4) ^ 2 := by ring
    have hRsz_sq : R.size + 4 ≤ (R.size + 4) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hQ_sq : qξ + 2 ≤ (qξ + 2) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hPowBd : (qSub + 1) * (4 * (qSub * R.size + 4) * (R.size + 3) + 8 * qSub.size + 40) ≤
        10 * (qξ + 2) ^ 2 * (R.size + 4) ^ 2 := by
      have h1 : 4 * (qSub * R.size + 4) * (R.size + 3) ≤ 4 * (qξ + 2) * (R.size + 4) ^ 2 := by
        have := Nat.mul_le_mul_left 4 hmul1; linarith only [this]
      have h2 : 8 * qSub.size + 40 ≤ 6 * (qξ + 2) * (R.size + 4) ^ 2 := by
        have h16 : 16 ≤ (R.size + 4) ^ 2 := by clear * -; ring_nf; omega
        nlinarith only [hqSub_sz, h16]
      have h3 : 4 * (qSub * R.size + 4) * (R.size + 3) + 8 * qSub.size + 40 ≤
          10 * (qξ + 2) * (R.size + 4) ^ 2 := by linarith only [h1, h2]
      calc (qSub + 1) * (4 * (qSub * R.size + 4) * (R.size + 3) + 8 * qSub.size + 40)
          ≤ (qξ + 2) * (10 * (qξ + 2) * (R.size + 4) ^ 2) := Nat.mul_le_mul (by omega) h3
        _ = 10 * (qξ + 2) ^ 2 * (R.size + 4) ^ 2 := by ring
    have hQS : (qξ + 2) * (R.size + 4) ≤ (qξ + 2) ^ 2 * (R.size + 4) ^ 2 :=
      Nat.mul_le_mul hQ_sq hRsz_sq
    have h64 : 64 ≤ (qξ + 2) ^ 2 * (R.size + 4) ^ 2 := by
      have ha : 4 ≤ (qξ + 2) ^ 2 := by clear * -; ring_nf; omega
      have hb : 16 ≤ (R.size + 4) ^ 2 := by clear * -; ring_nf; omega
      nlinarith only [ha, hb]
    have hk_bd : k * (20 * (qξ + 2) * (R.size + 4) + 60) ≤
        25 * (qξ + 2) ^ 2 * (R + 2) * (R.size + 4) ^ 2 := by
      have h1 : 20 * (qξ + 2) * (R.size + 4) + 60 ≤ 25 * (qξ + 2) ^ 2 * (R.size + 4) ^ 2 := by
        linarith only [hQS, h64]
      calc k * (20 * (qξ + 2) * (R.size + 4) + 60)
          ≤ (R + 2) * (25 * (qξ + 2) ^ 2 * (R.size + 4) ^ 2) := Nat.mul_le_mul (by omega) h1
        _ = 25 * (qξ + 2) ^ 2 * (R + 2) * (R.size + 4) ^ 2 := by ring
    have hUnit : (qξ + 2) ^ 2 * (R.size + 4) ^ 2 ≤
        (qξ + 2) ^ 2 * (R + 2) * (R.size + 4) ^ 2 := by
      have : (qξ + 2) ^ 2 * (R.size + 4) ^ 2 = (qξ + 2) ^ 2 * 1 * (R.size + 4) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hQ_U : qξ + 2 ≤ (qξ + 2) ^ 2 * (R.size + 4) ^ 2 :=
      le_trans hQ_sq (Nat.le_mul_of_pos_right _ (by clear * -; ring_nf; omega))
    have hqSub_U : qSub.size ≤ (qξ + 2) ^ 2 * (R.size + 4) ^ 2 := le_trans hqSub_sz (by omega)
    linarith only [hPowBd, hk_bd, hUnit, hQS, hQ_U, hqSub_U, h64]

end ParamProgs

/-! ## Section 5: Base-`C` points, `sqDist`, `sumKey`, `mex`, and `greedyColorLeft` -/

section GraphProgs

/-- Encode a point `x : Fin a → ℕ` as an `a`-element `Val.arr` of naturals. -/
def valOfPt {a : ℕ} (x : Fin a → ℕ) : Val := valOfFinVec valOfNat x

/-- Encode the table of base-`C` points `ptOf C a r` for `r : Fin R`. -/
def valOfPts (C a R : ℕ) : Val :=
  valOfFinVec (fun r : Fin R => valOfPt (ptOf C a r.1)) (fun r => r)

lemma valOfPt_eq_arr {a : ℕ} (x : Fin a → ℕ) :
    valOfPt x = .arr (List.ofFn fun i : Fin a => valOfNat (x i)) := by
  simp [valOfPt, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

lemma valOfPt_getD {a : ℕ} (x : Fin a → ℕ) (i : ℕ) (hi : i < a) :
    (List.ofFn fun j : Fin a => valOfNat (x j)).getD i (.int 0) = valOfNat (x ⟨i, hi⟩) := by
  have h := valOfFinVec_getD valOfNat x i hi
  simpa [List.map_ofFn, Function.comp_def] using h

lemma valOfPts_eq_arr (C a R : ℕ) :
    valOfPts C a R = .arr (List.ofFn fun r : Fin R => valOfPt (ptOf C a r.1)) := by
  simp [valOfPts, valOfFinVec, valOfList, List.map_ofFn, Function.comp_def]

lemma valOfPts_getD (C a R r : ℕ) (hr : r < R) :
    (List.ofFn fun s : Fin R => valOfPt (ptOf C a s.1)).getD r (.int 0) =
      valOfPt (ptOf C a r) := by
  have h := valOfFinVec_getD (fun s : Fin R => valOfPt (ptOf C a s.1)) (fun s : Fin R => s) r hr
  simpa [List.map_ofFn, Function.comp_def] using h

lemma bitLen_valOfPt_le {a U : ℕ} {x : Fin a → ℕ} (hx : ∀ i, x i ≤ U) :
    (valOfPt x).bitLen ≤ 1 + a * (U.size + 3) := by
  unfold valOfPt
  have h := bitLen_valOfFinVec_le (enc := valOfNat) (f := x) (B := U.size + 2)
    (fun i => by simp only [bitLen_valOfNat]; have := nat_size_mono' (hx i); omega)
  simpa only [show 1 + (U.size + 2) = U.size + 3 by omega] using h

lemma bitLen_valOfPts_le {C a R : ℕ} (hC : 0 < C) :
    (valOfPts C a R).bitLen ≤ 1 + R * (2 + a * (C.size + 3)) := by
  unfold valOfPts
  have h := bitLen_valOfFinVec_le (enc := fun r : Fin R => valOfPt (ptOf C a r.1))
    (f := fun r : Fin R => r) (B := 1 + a * (C.size + 3))
    (fun r => bitLen_valOfPt_le (fun i => le_of_lt (ptOf_lt hC a r.1 i)))
  simpa only [show 1 + (1 + a * (C.size + 3)) = 2 + a * (C.size + 3) by omega] using h

lemma bitLen_list_nat_le (xs : List ℕ) (U : ℕ) (hU : ∀ x ∈ xs, x ≤ U) :
    (valOfList valOfNat xs).bitLen ≤ 1 + xs.length * (U.size + 3) := by
  have h := bitLen_valOfList_le (enc := valOfNat) (xs := xs) (B := U.size + 2)
    (fun x hx => by simp only [bitLen_valOfNat]; have := nat_size_mono' (hU x hx); omega)
  simpa only [show 1 + (U.size + 2) = U.size + 3 by omega] using h

/-- Every colour assigned by `greedyColorLeftList C a R` is `< R`. -/
lemma greedyColorLeftList_lt_len (C a : ℕ) :
    ∀ R, ∀ c ∈ greedyColorLeftList C a R, c < R
  | 0, _, hc => by simp [greedyColorLeftList] at hc
  | R + 1, c, hc => by
    simp only [greedyColorLeftList, greedyColorLeftStep, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact Nat.lt_succ_of_lt (greedyColorLeftList_lt_len C a R c hc)
    · set cols := greedyColorLeftList C a R
      have hlen : cols.length = R := greedyColorLeftList_length C a R
      set used := (List.range cols.length).filterMap fun r' =>
        if sqDist (ptOf C a cols.length) (ptOf C a r') ≤ 2 * a then cols[r']? else none
      have hfm : used.length ≤ (List.range cols.length).length := by
        have hgen : ∀ (l : List ℕ) (f : ℕ → Option ℕ), (l.filterMap f).length ≤ l.length := by
          intro l f
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filterMap_cons, List.length_cons]
            cases f x <;> simp <;> omega
        exact hgen _ _
      have hmex := mex_le_length used
      rw [List.length_range, hlen] at hfm
      omega

/-- Build the length-`a` base-`C` digit vector `valOfPt (ptOf C a idx)` into `rOut`.
Modifies `rOut` and `base .. base + 2`. -/
def progBuildPtOne (C rA rIdx rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (base, .var rIdx), (base + 1, .const 0)])
    (.while (eLt (.var (base + 1)) (.var rA))
      (seqAssigns
        [(base + 2, .mod (.var base) (.const (C : ℤ))),
         (base, .div (.var base) (.const (C : ℤ))),
         (rOut, .push (.var rOut) (.var (base + 2))),
         (base + 1, .add (.var (base + 1)) (.const 1))]))

lemma progBuildPtOne_mods (C rA rIdx rOut base : ℕ) :
    (progBuildPtOne C rA rIdx rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 3)) := by
  intro r hr
  simp only [progBuildPtOne, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progBuildPtOne_spec (C rA rIdx rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (_ : rIdx < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutIdx : rOut ≠ rIdx) (a idx : ℕ) :
    DetSpec (progBuildPtOne C rA rIdx rOut base)
      (fun env => env rA = valOfNat a ∧ env rIdx = valOfNat idx)
      (fun _ env' => env' rOut = valOfPt (ptOf C a idx))
      (fun _ => 30 * (a + 2) ^ 2 * (C + 2) * (idx + 2)) := by
  let digs : ℕ → List ℕ := fun i => (List.range i).map fun j => (idx / C ^ j) % C
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧
    ∃ i ≤ a, env (base + 1) = valOfNat i ∧ env base = valOfNat (idx / C ^ i) ∧
      env rOut = valOfList valOfNat (digs i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 1)) with
    | some i => a - i
    | none => 0
  have hStep : ∀ env i, env (base + 1) = valOfNat i → env base = valOfNat (idx / C ^ i) →
      env rOut = valOfList valOfNat (digs i) →
      let t := idx / C ^ i
      let d := t % C
      let e1 := envSet env (base + 2) (valOfNat d)
      let e2 := envSet e1 base (valOfNat (idx / C ^ (i + 1)))
      let e3 := envSet e2 rOut (valOfList valOfNat (digs (i + 1)))
      evalAssigns env
        [(base + 2, .mod (.var base) (.const (C : ℤ))),
         (base, .div (.var base) (.const (C : ℤ))),
         (rOut, .push (.var rOut) (.var (base + 2))),
         (base + 1, .add (.var (base + 1)) (.const 1))] =
      (envSet e3 (base + 1) (valOfNat (i + 1)),
       3 + ((valOfNat t).bitLen + (valOfNat C).bitLen + (valOfNat t).bitLen * (valOfNat C).bitLen) +
         ((valOfNat t).bitLen + (valOfNat C).bitLen + (valOfNat t).bitLen * (valOfNat C).bitLen) +
         (2 * (valOfList valOfNat (digs i)).bitLen + 2 * (valOfNat d).bitLen) +
         (2 * (valOfNat i).bitLen + 6)) := by
    intro env i hI hT hO
    have hm := evalExpr_mod_const_nat env base C hT
    set e1 := envSet env (base + 2) (valOfNat ((idx / C ^ i) % C))
    have hd := evalExpr_div_const_nat e1 base C
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : base ≠ base + 2), hT])
    have hdivEq : idx / C ^ i / C = idx / C ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdivEq] at hd
    set e2 := envSet e1 base (valOfNat (idx / C ^ (i + 1)))
    have hp := evalExpr_push_var e2 rOut (base + 2) (v := valOfNat ((idx / C ^ i) % C))
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : rOut ≠ base),
          envSet_ne _ (by omega : rOut ≠ base + 2), hO, valOfList_eq_arr])
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 2 ≠ base), envSet_self])
    have hdigsEq : (digs i).map valOfNat ++ [valOfNat ((idx / C ^ i) % C)] =
        (digs (i + 1)).map valOfNat := by
      simp [digs, List.range_succ]
    rw [hdigsEq, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp
    set e3 := envSet e2 rOut (valOfList valOfNat (digs (i + 1)))
    have ha := evalExpr_add_one e3 (base + 1)
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ rOut),
          envSet_ne _ (by omega : base + 1 ≠ base),
          envSet_ne _ (by omega : base + 1 ≠ base + 2), hI])
    rw [evalAssigns_cons_eq hm, evalAssigns_cons_eq hd, evalAssigns_cons_eq hp,
      evalAssigns_singleton_eq ha]
    exact Prod.ext rfl (by omega)
  have hLoop := detSpec_while_uniform (eLt (.var (base + 1)) (.var rA)) _ Inv V
    (fun env => (evalAssigns env
      [(base + 2, .mod (.var base) (.const (C : ℤ))),
       (base, .div (.var base) (.const (C : ℤ))),
       (rOut, .push (.var rOut) (.var (base + 2))),
       (base + 1, .add (.var (base + 1)) (.const 1))]).2)
    (26 * (a + 2) * (C + 2) * (idx + 2))
    (5 * a + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLA, i, hi, hI, hT, hO⟩, hcond⟩ rfl _
      have hlt : i < a := by
        rw [(evalExpr_eLt_nat env (base + 1) rA hI hLA).1] at hcond
        exact of_decide_eq_true hcond
      rw [hStep env i hI hT hO]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base + 1), envSet_ne _ hOutA.symm,
          envSet_ne _ (by omega : rA ≠ base), envSet_ne _ (by omega : rA ≠ base + 2), hLA],
        i + 1, by omega, by simp,
        by simp [envSet_ne _ (by omega : base ≠ rOut)],
        by simp [envSet_ne _ (by omega : rOut ≠ base + 1)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLA, i, hi, hI, hT, hO⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) rA hI hLA hi
      have hsi : i.size ≤ a := le_trans (nat_size_mono' hi) (nat_size_le_self' a)
      have hsa : a.size ≤ a := nat_size_le_self' a
      have hst : (idx / C ^ i).size ≤ idx := le_trans (nat_size_mono' (Nat.div_le_self _ _)) (nat_size_le_self' idx)
      have hsC : C.size ≤ C := nat_size_le_self' C
      have hsd : ((idx / C ^ i) % C).size ≤ C :=
        le_trans (nat_size_mono' (le_of_lt (Nat.mod_lt _ hC))) hsC
      have hbl : (valOfList valOfNat (digs i)).bitLen ≤ 1 + a * (C + 3) := by
        have h1 := bitLen_list_nat_le (digs i) C (fun d hd => by
          simp only [digs, List.mem_map] at hd
          obtain ⟨_, _, rfl⟩ := hd
          exact le_of_lt (Nat.mod_lt _ hC))
        have hlen : (digs i).length = i := by simp [digs]
        rw [hlen] at h1
        have := Nat.mul_le_mul hi (by omega : C.size + 3 ≤ C + 3)
        omega
      rw [hStep env i hI hT hO]
      dsimp only
      simp only [bitLen_valOfNat]
      have hU1 : (idx / C ^ i).size + 2 ≤ idx + 2 := by omega
      have hU2 : C.size + 2 ≤ C + 2 := by omega
      have hmulTC : ((idx / C ^ i).size + 2) * (C.size + 2) ≤ (idx + 2) * (C + 2) :=
        Nat.mul_le_mul hU1 hU2
      have hP1 : (idx + 2) * (C + 2) ≤ (a + 2) * (C + 2) * (idx + 2) := by
        calc (idx + 2) * (C + 2) = 1 * (C + 2) * (idx + 2) := by ring
          _ ≤ (a + 2) * (C + 2) * (idx + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hP2 : a * (C + 3) ≤ 2 * (a + 2) * (C + 2) * (idx + 2) := by
        have hA : a * (C + 3) ≤ (a + 2) * (2 * (C + 2)) := Nat.mul_le_mul (by omega) (by omega)
        calc a * (C + 3) ≤ (a + 2) * (2 * (C + 2)) := hA
          _ = 2 * (a + 2) * (C + 2) * 1 := by ring
          _ ≤ 2 * (a + 2) * (C + 2) * (idx + 2) := Nat.mul_le_mul_left _ (by omega)
      have hP3 : a + 2 ≤ (a + 2) * (C + 2) * (idx + 2) := by
        calc a + 2 = (a + 2) * 1 * 1 := by ring
          _ ≤ (a + 2) * (C + 2) * (idx + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      have hP4 : C + 2 ≤ (a + 2) * (C + 2) * (idx + 2) := by
        calc C + 2 = 1 * (C + 2) * 1 := by ring
          _ ≤ (a + 2) * (C + 2) * (idx + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
      have hP5 : idx + 2 ≤ (a + 2) * (C + 2) * (idx + 2) := by
        calc idx + 2 = 1 * 1 * (idx + 2) := by ring
          _ ≤ (a + 2) * (C + 2) * (idx + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      have hP6 : 8 ≤ (a + 2) * (C + 2) * (idx + 2) := by
        have : 2 * 2 * 2 ≤ (a + 2) * (C + 2) * (idx + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      have h26 : 26 * (a + 2) * (C + 2) * (idx + 2) = 26 * ((a + 2) * (C + 2) * (idx + 2)) := by ring
      have h2' : 2 * (a + 2) * (C + 2) * (idx + 2) = 2 * ((a + 2) * (C + 2) * (idx + 2)) := by ring
      linarith only [hguard, hsi, hsa, hst, hsC, hsd, hbl, hmulTC, hP1, hP2, hP3, hP4, hP5, hP6, h26, h2'])
    (by
      rintro env ⟨hLA, i, hi, hI, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) rA hI hLA hi
      have hsa := nat_size_le_self' a
      omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rOut, .emptyArr), (base, .var rIdx), (base + 1, .const 0)] _)
    hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLIdx⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env),
      evalAssigns_cons_eq (evalExpr_var _ rIdx),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    have hidx' : envSet env rOut (.arr []) rIdx = valOfNat idx := by
      rw [envSet_ne _ hOutIdx.symm, hLIdx]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 1),
        envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA],
      0, Nat.zero_le a, by simp,
      by simp [hidx'],
      by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ (by omega : rOut ≠ base),
        digs, valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLA, i, hi, hI, _, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < a := by
      rw [(evalExpr_eLt_nat env₂ (base + 1) rA hI hLA).1] at hcond
      exact of_decide_eq_false hcond
    have hia : i = a := by omega
    subst hia
    rw [hO, valOfList_eq_arr, valOfPt_eq_arr]
    congr 1
    refine List.ext_getElem (by simp [digs]) fun j hj₁ hj₂ => ?_
    simp [digs, ptOf]
  · rintro env env₁ ⟨_, hLIdx⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env),
      evalAssigns_cons_eq (evalExpr_var _ rIdx),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have hidx' : (envSet env rOut (.arr []) rIdx).bitLen = idx.size + 2 := by
      rw [envSet_ne _ hOutIdx.symm, hLIdx, bitLen_valOfNat]
    rw [hidx']
    have h1 : a * (26 * (a + 2) * (C + 2) * (idx + 2)) ≤
        26 * (a + 2) ^ 2 * (C + 2) * (idx + 2) := by
      calc a * (26 * (a + 2) * (C + 2) * (idx + 2))
          ≤ (a + 2) * (26 * (a + 2) * (C + 2) * (idx + 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = 26 * (a + 2) ^ 2 * (C + 2) * (idx + 2) := by ring
    have h2 : idx.size ≤ idx := nat_size_le_self' idx
    have hRem : 1 + (1 + 1 + (1 + (idx + 2) + 2)) + (5 * a + 17) ≤
        4 * ((a + 2) ^ 2 * (C + 2) * (idx + 2)) := by
      clear * -; ring_nf; omega
    have h26 : 26 * (a + 2) ^ 2 * (C + 2) * (idx + 2) = 26 * ((a + 2) ^ 2 * (C + 2) * (idx + 2)) := by ring
    have h30 : 30 * (a + 2) ^ 2 * (C + 2) * (idx + 2) = 30 * ((a + 2) ^ 2 * (C + 2) * (idx + 2)) := by ring
    linarith only [h1, h2, hRem, h26, h30]

/-- Build the table `valOfPts C a R` of all `R` base-`C` points into `rOut`.
Modifies `rOut` and `base .. base + 4`. -/
def progBuildPts (C rA rR rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (base, .const 0)])
    (.while (eLt (.var base) (.var rR))
      (.seq (progBuildPtOne C rA base (base + 1) (base + 2))
        (seqAssigns [(rOut, .push (.var rOut) (.var (base + 1))),
                     (base, .add (.var base) (.const 1))])))

lemma progBuildPts_mods (C rA rR rOut base : ℕ) :
    (progBuildPts C rA rR rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 5)) := by
  intro r hr
  simp only [progBuildPts, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with (rfl | rfl) | h
  · left; rfl
  · right; omega
  rcases h with h1 | (rfl | rfl)
  · have := progBuildPtOne_mods C rA base (base + 1) (base + 2) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
  · left; rfl
  · right; omega

theorem progBuildPts_spec (C rA rR rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (hR : rR < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR) (a R : ℕ) :
    DetSpec (progBuildPts C rA rR rOut base)
      (fun env => env rA = valOfNat a ∧ env rR = valOfNat R)
      (fun _ env' => env' rOut = valOfPts C a R)
      (fun _ => 45 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2)) := by
  let ptsUpTo : ℕ → List Val := fun r => (List.range r).map fun s => valOfPt (ptOf C a s)
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧ env rR = valOfNat R ∧
    ∃ r ≤ R, env base = valOfNat r ∧ env rOut = .arr (ptsUpTo r)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some r => R - r
    | none => 0
  have hbl_pts : ∀ r ≤ R, (Val.arr (ptsUpTo r)).bitLen ≤ 1 + R * (2 + a * (C + 3)) := by
    intro r hr
    have h1 := bitLen_valOfList_le (enc := fun s => valOfPt (ptOf C a s)) (xs := List.range r)
      (B := 1 + a * (C + 3)) (fun s _ => le_trans (bitLen_valOfPt_le (fun i => le_of_lt (ptOf_lt hC a s i)))
        (by have := nat_size_le_self' C; have := Nat.mul_le_mul_left a (by omega : C.size + 3 ≤ C + 3); omega))
    simp only [valOfList, List.length_range] at h1
    have h2 : r * (1 + (1 + a * (C + 3))) ≤ R * (2 + a * (C + 3)) :=
      Nat.mul_le_mul hr (by omega)
    exact le_trans h1 (by omega)
  have hBody : DetSpec
      (.seq (progBuildPtOne C rA base (base + 1) (base + 2))
        (seqAssigns [(rOut, .push (.var rOut) (.var (base + 1))),
                     (base, .add (.var base) (.const 1))]))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var base) (.var rR))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 40 * (a + 2) ^ 2 * (R + 2) * (C + 2)) := by
    intro env ⟨⟨hLA, hLR, r, hr, hI, hO⟩, hcond⟩
    have hlt : r < R := by
      rw [(evalExpr_eLt_nat env base rR hI hLR).1] at hcond
      exact of_decide_eq_true hcond
    let Mid : (ℕ → Val) → Prop := fun e =>
      e rA = valOfNat a ∧ e rR = valOfNat R ∧ e base = valOfNat r ∧
      e rOut = .arr (ptsUpTo r) ∧ e (base + 1) = valOfPt (ptOf C a r)
    have h1 : DetSpec (progBuildPtOne C rA base (base + 1) (base + 2))
        (fun e => e = env) (fun _ e₁ => Mid e₁)
        (fun _ => 30 * (a + 2) ^ 2 * (C + 2) * (r + 2)) :=
      detSpec_weaken
        (progBuildPtOne_spec C rA base (base + 1) (base + 2) hC (by omega) (by omega) (by omega)
          (by omega) (by omega) a r)
        (fun _ hEq => by subst hEq; exact ⟨hLA, hI⟩)
        (fun e e₁ hEq hPt hfr => by
          subst hEq
          have hfr' := frame_of_mods_Ico (progBuildPtOne_mods C rA base (base + 1) (base + 2)) hfr
          exact ⟨by rw [hfr' rA (by omega) (by omega), hLA],
            by rw [hfr' rR (by omega) (by omega), hLR],
            by rw [hfr' base (by omega) (by omega), hI],
            by rw [hfr' rOut (by omega) (by omega), hO], hPt⟩)
        (fun _ _ => le_rfl)
    have h2 := detSpec_seqAssigns
      [(rOut, .push (.var rOut) (.var (base + 1))), (base, .add (.var base) (.const 1))] Mid
    have hseq := detSpec_seq_chain h1 h2
      (Post := fun _ env' => Inv env' ∧ V env' < V env)
      (B := fun _ => 40 * (a + 2) ^ 2 * (R + 2) * (C + 2))
      (by
        rintro env' env₁ env₂ hEq ⟨hA1, hR1, hI1, hO1, hPt1⟩ rfl _
        subst hEq
        have hp := evalExpr_push_var env₁ rOut (base + 1) hO1 hPt1
        have hEqPts : ptsUpTo r ++ [valOfPt (ptOf C a r)] = ptsUpTo (r + 1) := by
          simp [ptsUpTo, List.range_succ]
        rw [hEqPts] at hp
        have ha := evalExpr_add_one (envSet env₁ rOut (.arr (ptsUpTo (r + 1)))) base
          (by rw [envSet_ne _ (by omega : base ≠ rOut), hI1])
        rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hA1],
          by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hR1],
          r + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩, ?_⟩
        simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega)
      (by
        rintro env' env₁ hEq ⟨_, _, hI1, hO1, hPt1⟩
        subst hEq
        have hp := evalExpr_push_var env₁ rOut (base + 1) hO1 hPt1
        have ha := evalExpr_add_one (envSet env₁ rOut (.arr (ptsUpTo r ++ [valOfPt (ptOf C a r)])))
          base (by rw [envSet_ne _ (by omega : base ≠ rOut), hI1])
        rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]
        dsimp only
        have hbl1 := hbl_pts r hr
        have hbl2 : (valOfPt (ptOf C a r)).bitLen ≤ 1 + a * (C + 3) :=
          le_trans (bitLen_valOfPt_le (fun i => le_of_lt (ptOf_lt hC a r i)))
            (by have := nat_size_le_self' C; have := Nat.mul_le_mul_left a (by omega : C.size + 3 ≤ C + 3); omega)
        have hsr : r.size ≤ R := le_trans (nat_size_mono' hr) (nat_size_le_self' R)
        have hP1 : 30 * (a + 2) ^ 2 * (C + 2) * (r + 2) ≤ 30 * (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          calc 30 * (a + 2) ^ 2 * (C + 2) * (r + 2)
              ≤ 30 * (a + 2) ^ 2 * (C + 2) * (R + 2) := Nat.mul_le_mul_left _ (by omega)
            _ = 30 * (a + 2) ^ 2 * (R + 2) * (C + 2) := by ring
        have hP2 : R * (2 + a * (C + 3)) ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          have hA : 2 + a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) := by
            have : a * (C + 3) ≤ (a + 1) * (2 * (C + 2)) := Nat.mul_le_mul (by omega) (by omega)
            have : 2 * (a + 1) ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
            nlinarith only [‹a * (C + 3) ≤ (a + 1) * (2 * (C + 2))›, ‹2 * (a + 1) ≤ (a + 2) ^ 2›]
          calc R * (2 + a * (C + 3)) ≤ (R + 2) * ((a + 2) ^ 2 * (C + 2)) := Nat.mul_le_mul (by omega) hA
            _ = (a + 2) ^ 2 * (R + 2) * (C + 2) := by ring
        have hP3 : a * (C + 3) ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          have hA : a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) := by
            have : a * (C + 3) ≤ (a + 1) * (2 * (C + 2)) := Nat.mul_le_mul (by omega) (by omega)
            have : 2 * (a + 1) ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
            nlinarith only [‹a * (C + 3) ≤ (a + 1) * (2 * (C + 2))›, ‹2 * (a + 1) ≤ (a + 2) ^ 2›]
          calc a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) := hA
            _ = (a + 2) ^ 2 * 1 * (C + 2) := by ring
            _ ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have hP4 : R + 2 ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          have : 1 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          calc R + 2 = 1 * (R + 2) * 1 := by ring
            _ ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ this) (by omega)
        have hP0 : 16 ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          have ha : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hbc : 4 ≤ (R + 2) * (C + 2) := by clear * -; ring_nf; omega
          calc 16 = 4 * 4 := by norm_num
            _ ≤ (a + 2) ^ 2 * ((R + 2) * (C + 2)) := Nat.mul_le_mul ha hbc
            _ = (a + 2) ^ 2 * (R + 2) * (C + 2) := by ring
        have h30 : 30 * (a + 2) ^ 2 * (R + 2) * (C + 2) = 30 * ((a + 2) ^ 2 * (R + 2) * (C + 2)) := by ring
        have h40 : 40 * (a + 2) ^ 2 * (R + 2) * (C + 2) = 40 * ((a + 2) ^ 2 * (R + 2) * (C + 2)) := by ring
        simp only [bitLen_valOfNat]
        linarith only [hbl1, hbl2, hsr, hP1, hP2, hP3, hP4, hP0, h30, h40])
    exact hseq env rfl
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rR)) _ Inv V
    (fun _ => 40 * (a + 2) ^ 2 * (R + 2) * (C + 2))
    (43 * (a + 2) ^ 2 * (R + 2) * (C + 2))
    (5 * R + 17)
    hBody
    (by
      rintro env ⟨_, hLR, r, hr, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hr
      have hsR := nat_size_le_self' R
      have hP : 5 * R + 17 ≤ 3 * ((a + 2) ^ 2 * (R + 2) * (C + 2)) := by
        have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
        have h8 : 8 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) := by
          calc 8 * (R + 2) = 4 * (R + 2) * 2 := by ring
            _ ≤ (a + 2) ^ 2 * (R + 2) * (C + 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) (by omega)
        omega
      have h40 : 40 * (a + 2) ^ 2 * (R + 2) * (C + 2) = 40 * ((a + 2) ^ 2 * (R + 2) * (C + 2)) := by ring
      have h43 : 43 * (a + 2) ^ 2 * (R + 2) * (C + 2) = 43 * ((a + 2) ^ 2 * (R + 2) * (C + 2)) := by ring
      linarith only [hguard, hsR, hP, h40, h43])
    (by
      rintro env ⟨_, hLR, r, hr, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hr
      have hsR := nat_size_le_self' R
      omega)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .emptyArr), (base, .const 0)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLR⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA],
      by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hLR],
      0, Nat.zero_le R, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base), ptsUpTo]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, hLR, r, hr, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ r < R := by
      rw [(evalExpr_eLt_nat env₂ base rR hI hLR).1] at hcond
      exact of_decide_eq_false hcond
    have hrR : r = R := by omega
    subst hrR
    rw [hO, valOfPts_eq_arr]
    congr 1
    refine List.ext_getElem (by simp [ptsUpTo]) fun j hj₁ hj₂ => ?_
    simp [ptsUpTo]
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have h1 : R * (43 * (a + 2) ^ 2 * (R + 2) * (C + 2)) ≤
        43 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) := by
      calc R * (43 * (a + 2) ^ 2 * (R + 2) * (C + 2))
          ≤ (R + 2) * (43 * (a + 2) ^ 2 * (R + 2) * (C + 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = 43 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) := by ring
    have h2 : 5 * R + 22 ≤ 2 * ((a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2)) := by
      have ha : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hr : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
      have h8 : 8 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) := by
        calc 8 * (R + 2) = 4 * (R + 2) * 2 := by ring
          _ ≤ (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul ha hr) (by omega)
      omega
    have h43 : 43 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) = 43 * ((a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2)) := by ring
    have h45 : 45 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) = 45 * ((a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2)) := by ring
    linarith only [h1, h2, h43, h45]

/-- Compute `sqDist x y` into `rOut` from length `a` in `rA` and point arrays `x, y` in
`rPx, rPy`. Modifies `rOut` and `base .. base + 4`. -/
def progSqDist (rA rPx rPy rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .const 0), (base, .const 0)])
    (.while (eLt (.var base) (.var rA))
      (seqAssigns
        [(base + 1, .get (.var rPx) (.var base)),
         (base + 2, .get (.var rPy) (.var base)),
         (base + 3, .sub (.var (base + 1)) (.var (base + 2))),
         (base + 4, .mul (.var (base + 3)) (.var (base + 3))),
         (rOut, .add (.var rOut) (.var (base + 4))),
         (base, .add (.var base) (.const 1))]))

lemma progSqDist_mods (rA rPx rPy rOut base : ℕ) :
    (progSqDist rA rPx rPy rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 5)) := by
  intro r hr
  simp only [progSqDist, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progSqDist_spec (rA rPx rPy rOut base : ℕ)
    (hA : rA < base) (hPx : rPx < base) (hPy : rPy < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutPx : rOut ≠ rPx) (hOutPy : rOut ≠ rPy)
    {a U : ℕ} (x y : Fin a → ℕ) (hx : ∀ i, x i ≤ U) (hy : ∀ i, y i ≤ U) :
    DetSpec (progSqDist rA rPx rPy rOut base)
      (fun env => env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y)
      (fun _ env' => env' rOut = valOfNat (sqDist x y))
      (fun _ => 45 * (a + 2) ^ 2 * (U + 2) ^ 2) := by
  let partSum : ℕ → ℕ := fun i =>
    ∑ j ∈ Finset.range i, if hj : j < a then ((x ⟨j, hj⟩ : ℤ) - (y ⟨j, hj⟩ : ℤ)).natAbs ^ 2 else 0
  have hpart_le : ∀ i ≤ a, partSum i ≤ a * U ^ 2 := by
    intro i hi
    have h1 : partSum i ≤ ∑ _j ∈ Finset.range i, U ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hj
      · have hx' := hx ⟨j, hj⟩
        have hy' := hy ⟨j, hj⟩
        have habs : ((x ⟨j, hj⟩ : ℤ) - (y ⟨j, hj⟩ : ℤ)).natAbs ≤ U := by omega
        exact Nat.pow_le_pow_left habs 2
      · exact Nat.zero_le _
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hi)
  have hpart_full : partSum a = sqDist x y := by
    unfold sqDist partSum
    rw [show (∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)).natAbs ^ 2) =
        ∑ i : Fin a, (fun j => if hj : j < a then ((x ⟨j, hj⟩ : ℤ) - (y ⟨j, hj⟩ : ℤ)).natAbs ^ 2 else 0) i.1 from
      Finset.sum_congr rfl fun i _ => by simp]
    exact (Fin.sum_univ_eq_sum_range (fun j => if hj : j < a then ((x ⟨j, hj⟩ : ℤ) - (y ⟨j, hj⟩ : ℤ)).natAbs ^ 2 else 0) a).symm
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y ∧
    ∃ i ≤ a, env base = valOfNat i ∧ env rOut = valOfNat (partSum i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => a - i
    | none => 0
  set bodyList : List (ℕ × Expr) :=
    [(base + 1, .get (.var rPx) (.var base)),
     (base + 2, .get (.var rPy) (.var base)),
     (base + 3, .sub (.var (base + 1)) (.var (base + 2))),
     (base + 4, .mul (.var (base + 3)) (.var (base + 3))),
     (rOut, .add (.var rOut) (.var (base + 4))),
     (base, .add (.var base) (.const 1))]
  have hStep : ∀ env i (hlt : i < a),
      env rPx = valOfPt x → env rPy = valOfPt y →
      env base = valOfNat i → env rOut = valOfNat (partSum i) →
      let xi := x ⟨i, hlt⟩
      let yi := y ⟨i, hlt⟩
      let d : ℤ := (xi : ℤ) - (yi : ℤ)
      let e1 := envSet env (base + 1) (valOfNat xi)
      let e2 := envSet e1 (base + 2) (valOfNat yi)
      let e3 := envSet e2 (base + 3) (valOfInt d)
      let e4 := envSet e3 (base + 4) (valOfNat (d.natAbs ^ 2))
      let e5 := envSet e4 rOut (valOfNat (partSum (i + 1)))
      (evalAssigns env bodyList).1 = envSet e5 base (valOfNat (i + 1)) ∧
      (evalAssigns env bodyList).2 ≤ 40 * (a + 2) * (U + 2) ^ 2 := by
    intro env i hlt hLx hLy hI hO
    set xi := x ⟨i, hlt⟩
    set yi := y ⟨i, hlt⟩
    set d : ℤ := (xi : ℤ) - (yi : ℤ)
    have hg1 := evalExpr_get env rPx base (by rw [hLx, valOfPt_eq_arr]) hI
    rw [valOfPt_getD x i hlt, ← valOfPt_eq_arr] at hg1
    set e1 := envSet env (base + 1) (valOfNat xi)
    have hg2 := evalExpr_get e1 rPy base
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rPy ≠ base + 1), hLy, valOfPt_eq_arr])
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : base ≠ base + 1), hI])
    rw [valOfPt_getD y i hlt, ← valOfPt_eq_arr] at hg2
    set e2 := envSet e1 (base + 2) (valOfNat yi)
    have hsub := evalExpr_sub_int e2 (base + 1) (base + 2) (a := (xi : ℤ)) (b := (yi : ℤ))
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ base + 2), envSet_self]; rfl)
      (by dsimp only [e2]; rw [envSet_self]; rfl)
    set e3 := envSet e2 (base + 3) (valOfInt d)
    have hmul := evalExpr_mul_int e3 (base + 3) (base + 3) (a := d) (b := d)
      (by dsimp only [e3]; rw [envSet_self]) (by dsimp only [e3]; rw [envSet_self])
    have hd_sq : valOfInt (d * d) = valOfNat (d.natAbs ^ 2) := by
      simp only [valOfInt, valOfNat]
      congr 1
      rw [← sq, Int.natCast_pow, Int.natCast_natAbs, sq_abs]
    rw [hd_sq] at hmul
    set e4 := envSet e3 (base + 4) (valOfNat (d.natAbs ^ 2))
    have hadd1 := evalExpr_add_nat e4 rOut (base + 4)
      (by dsimp only [e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rOut ≠ base + 4),
          envSet_ne _ (by omega : rOut ≠ base + 3), envSet_ne _ (by omega : rOut ≠ base + 2),
          envSet_ne _ (by omega : rOut ≠ base + 1), hO])
      (by dsimp only [e4]; rw [envSet_self])
    have hpart_succ : partSum i + d.natAbs ^ 2 = partSum (i + 1) := by
      simp only [partSum, Finset.sum_range_succ, hlt, ↓reduceDIte, d, xi, yi]
    rw [hpart_succ] at hadd1
    set e5 := envSet e4 rOut (valOfNat (partSum (i + 1)))
    have hadd2 := evalExpr_add_one e5 base
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base ≠ rOut),
          envSet_ne _ (by omega : base ≠ base + 4), envSet_ne _ (by omega : base ≠ base + 3),
          envSet_ne _ (by omega : base ≠ base + 2), envSet_ne _ (by omega : base ≠ base + 1), hI])
    simp only [bodyList]
    rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hsub,
      evalAssigns_cons_eq hmul, evalAssigns_cons_eq hadd1, evalAssigns_singleton_eq hadd2]
    refine ⟨rfl, ?_⟩
    have hblx : (valOfPt x).bitLen ≤ 1 + a * (U + 3) :=
      le_trans (bitLen_valOfPt_le hx) (by have := nat_size_le_self' U; have := Nat.mul_le_mul_left a (by omega : U.size + 3 ≤ U + 3); omega)
    have hbly : (valOfPt y).bitLen ≤ 1 + a * (U + 3) :=
      le_trans (bitLen_valOfPt_le hy) (by have := nat_size_le_self' U; have := Nat.mul_le_mul_left a (by omega : U.size + 3 ≤ U + 3); omega)
    have hsi : i.size ≤ a := le_trans (nat_size_mono' (le_of_lt hlt)) (nat_size_le_self' a)
    have hsx : xi.size ≤ U := le_trans (nat_size_mono' (hx ⟨i, hlt⟩)) (nat_size_le_self' U)
    have hsy : yi.size ≤ U := le_trans (nat_size_mono' (hy ⟨i, hlt⟩)) (nat_size_le_self' U)
    have hsd : d.natAbs.size ≤ U := by
      have habs : d.natAbs ≤ U := by
        have := hx ⟨i, hlt⟩; have := hy ⟨i, hlt⟩; omega
      exact le_trans (nat_size_mono' habs) (nat_size_le_self' U)
    have hsd2 : (d.natAbs ^ 2).size ≤ 2 * U + 1 :=
      le_trans (nat_size_pow_le d.natAbs 2) (by omega)
    have hsp : (partSum i).size ≤ a + 2 * U + 1 := by
      have h1 := nat_size_mono' (hpart_le i (le_of_lt hlt))
      have h2 := nat_size_mul_le' a (U ^ 2)
      have h3 := nat_size_pow_le U 2
      have h4 := nat_size_le_self' a
      have h5 := nat_size_le_self' U
      omega
    have hmulD : (d.natAbs.size + 2) * (d.natAbs.size + 2) ≤ (U + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hA1 : a * (U + 3) ≤ 2 * (a + 2) * (U + 2) ^ 2 := by
      have hU2 : U + 3 ≤ 2 * (U + 2) ^ 2 := by clear * -; ring_nf; omega
      calc a * (U + 3) ≤ (a + 2) * (2 * (U + 2) ^ 2) := Nat.mul_le_mul (by omega) hU2
        _ = 2 * (a + 2) * (U + 2) ^ 2 := by ring
    have hA2 : (U + 2) ^ 2 ≤ (a + 2) * (U + 2) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have hA3 : a + 2 ≤ (a + 2) * (U + 2) ^ 2 := Nat.le_mul_of_pos_right _ (by clear * -; ring_nf; omega)
    have hA4 : U + 2 ≤ (U + 2) ^ 2 := by clear * -; ring_nf; omega
    have hA0 : 8 ≤ (a + 2) * (U + 2) ^ 2 := by
      have : 2 * 4 ≤ (a + 2) * (U + 2) ^ 2 := Nat.mul_le_mul (by omega) (by clear * -; ring_nf; omega)
      omega
    simp only [bitLen_valOfNat, bitLen_valOfInt]
    have hax : (xi : ℤ).natAbs = xi := Int.natAbs_natCast xi
    have hay : (yi : ℤ).natAbs = yi := Int.natAbs_natCast yi
    rw [hax, hay]
    have h40 : 40 * (a + 2) * (U + 2) ^ 2 = 40 * ((a + 2) * (U + 2) ^ 2) := by ring
    have h2' : 2 * (a + 2) * (U + 2) ^ 2 = 2 * ((a + 2) * (U + 2) ^ 2) := by ring
    linarith only [hblx, hbly, hsi, hsx, hsy, hsd, hsd2, hsp, hmulD, hA1, hA2, hA3, hA4, hA0, h40, h2']
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rA)) (seqAssigns bodyList) Inv V
    (fun env => (evalAssigns env bodyList).2)
    (42 * (a + 2) * (U + 2) ^ 2)
    (5 * a + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLA, hLx, hLy, i, hi, hI, hO⟩, hcond⟩ rfl _
      have hlt : i < a := by
        rw [(evalExpr_eLt_nat env base rA hI hLA).1] at hcond
        exact of_decide_eq_true hcond
      rw [(hStep env i hlt hLx hLy hI hO).1]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm,
          envSet_ne _ (by omega : rA ≠ base + 4), envSet_ne _ (by omega : rA ≠ base + 3),
          envSet_ne _ (by omega : rA ≠ base + 2), envSet_ne _ (by omega : rA ≠ base + 1), hLA],
        by simp [envSet_ne _ (by omega : rPx ≠ base), envSet_ne _ hOutPx.symm,
          envSet_ne _ (by omega : rPx ≠ base + 4), envSet_ne _ (by omega : rPx ≠ base + 3),
          envSet_ne _ (by omega : rPx ≠ base + 2), envSet_ne _ (by omega : rPx ≠ base + 1), hLx],
        by simp [envSet_ne _ (by omega : rPy ≠ base), envSet_ne _ hOutPy.symm,
          envSet_ne _ (by omega : rPy ≠ base + 4), envSet_ne _ (by omega : rPy ≠ base + 3),
          envSet_ne _ (by omega : rPy ≠ base + 2), envSet_ne _ (by omega : rPy ≠ base + 1), hLy],
        i + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLA, hLx, hLy, i, hi, hI, hO⟩ hcond
      have hlt : i < a := by
        rw [(evalExpr_eLt_nat env base rA hI hLA).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env base rA hI hLA hi
      have hsa := nat_size_le_self' a
      have hc := (hStep env i hlt hLx hLy hI hO).2
      have hG : 5 * a + 17 ≤ 2 * ((a + 2) * (U + 2) ^ 2) := by
        have h4 : 4 ≤ (U + 2) ^ 2 := by clear * -; ring_nf; omega
        have : 8 * (a + 2) ≤ 2 * ((a + 2) * (U + 2) ^ 2) := by
          calc 8 * (a + 2) = 2 * ((a + 2) * 4) := by ring
            _ ≤ 2 * ((a + 2) * (U + 2) ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h4)
        omega
      have h40 : 40 * (a + 2) * (U + 2) ^ 2 = 40 * ((a + 2) * (U + 2) ^ 2) := by ring
      have h42 : 42 * (a + 2) * (U + 2) ^ 2 = 42 * ((a + 2) * (U + 2) ^ 2) := by ring
      linarith only [hguard, hsa, hc, hG, h40, h42])
    (by
      rintro env ⟨hLA, _, _, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rA hI hLA hi
      have hsa := nat_size_le_self' a
      omega)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .const 0), (base, .const 0)] _) hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLx, hLy⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA],
      by simp [envSet_ne _ (by omega : rPx ≠ base), envSet_ne _ hOutPx.symm, hLx],
      by simp [envSet_ne _ (by omega : rPy ≠ base), envSet_ne _ hOutPy.symm, hLy],
      0, Nat.zero_le a, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base), partSum]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLA, _, _, i, hi, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < a := by
      rw [(evalExpr_eLt_nat env₂ base rA hI hLA).1] at hcond
      exact of_decide_eq_false hcond
    have hia : i = a := by omega
    subst hia
    rw [hO, hpart_full]
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have h1 : a * (42 * (a + 2) * (U + 2) ^ 2) ≤ 42 * (a + 2) ^ 2 * (U + 2) ^ 2 := by
      calc a * (42 * (a + 2) * (U + 2) ^ 2)
          ≤ (a + 2) * (42 * (a + 2) * (U + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 42 * (a + 2) ^ 2 * (U + 2) ^ 2 := by ring
    have h2 : 5 * a + 23 ≤ 3 * ((a + 2) ^ 2 * (U + 2) ^ 2) := by
      have ha : a + 2 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hu : 4 ≤ (U + 2) ^ 2 := by clear * -; ring_nf; omega
      have : 12 * (a + 2) ≤ 3 * ((a + 2) ^ 2 * (U + 2) ^ 2) := by
        calc 12 * (a + 2) = 3 * ((a + 2) * 4) := by ring
          _ ≤ 3 * ((a + 2) ^ 2 * (U + 2) ^ 2) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha hu)
      omega
    have h42 : 42 * (a + 2) ^ 2 * (U + 2) ^ 2 = 42 * ((a + 2) ^ 2 * (U + 2) ^ 2) := by ring
    have h45 : 45 * (a + 2) ^ 2 * (U + 2) ^ 2 = 45 * ((a + 2) ^ 2 * (U + 2) ^ 2) := by ring
    linarith only [h1, h2, h42, h45]

/-- Compute `sumKey C a x y` into `rOut` from length `a` in `rA` and point arrays `x, y` in
`rPx, rPy`. Modifies `rOut` and `base .. base + 5`. -/
def progSumKey (C rA rPx rPy rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .const 0), (base, .const 0), (base + 1, .const 1)])
    (.while (eLt (.var base) (.var rA))
      (seqAssigns
        [(base + 2, .get (.var rPx) (.var base)),
         (base + 3, .get (.var rPy) (.var base)),
         (base + 4, .add (.var (base + 2)) (.var (base + 3))),
         (base + 5, .mul (.var (base + 4)) (.var (base + 1))),
         (rOut, .add (.var rOut) (.var (base + 5))),
         (base + 1, .mul (.var (base + 1)) (.const ((2 * C : ℕ) : ℤ))),
         (base, .add (.var base) (.const 1))]))

lemma progSumKey_mods (C rA rPx rPy rOut base : ℕ) :
    (progSumKey C rA rPx rPy rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 6)) := by
  intro r hr
  simp only [progSumKey, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progSumKey_spec (C rA rPx rPy rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (hPx : rPx < base) (hPy : rPy < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutPx : rOut ≠ rPx) (hOutPy : rOut ≠ rPy)
    {a : ℕ} (x y : Fin a → ℕ) (hx : ∀ i, x i < C) (hy : ∀ i, y i < C) :
    DetSpec (progSumKey C rA rPx rPy rOut base)
      (fun env => env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y)
      (fun _ env' => env' rOut = valOfNat (sumKey C a x y))
      (fun _ => 70 * (a + 2) ^ 2 * (C + 2) ^ 2) := by
  let partKey : ℕ → ℕ := fun i =>
    ∑ j ∈ Finset.range i, if hj : j < a then (x ⟨j, hj⟩ + y ⟨j, hj⟩) * (2 * C) ^ j else 0
  have hpart_full : partKey a = sumKey C a x y := by
    unfold sumKey partKey
    rw [show (∑ i : Fin a, (x i + y i) * (2 * C) ^ (i : ℕ)) =
        ∑ i : Fin a, (fun j => if hj : j < a then (x ⟨j, hj⟩ + y ⟨j, hj⟩) * (2 * C) ^ j else 0) i.1 from
      Finset.sum_congr rfl fun i _ => by simp]
    exact (Fin.sum_univ_eq_sum_range (fun j => if hj : j < a then (x ⟨j, hj⟩ + y ⟨j, hj⟩) * (2 * C) ^ j else 0) a).symm
  have hpart_lt : ∀ i ≤ a, partKey i < (2 * C) ^ a := by
    intro i hi
    have hle : partKey i ≤ partKey a :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    rw [hpart_full] at hle
    exact lt_of_le_of_lt hle (sumKey_lt hC hx hy)
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y ∧
    ∃ i ≤ a, env base = valOfNat i ∧ env (base + 1) = valOfNat ((2 * C) ^ i) ∧
      env rOut = valOfNat (partKey i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => a - i
    | none => 0
  set bodyList : List (ℕ × Expr) :=
    [(base + 2, .get (.var rPx) (.var base)),
     (base + 3, .get (.var rPy) (.var base)),
     (base + 4, .add (.var (base + 2)) (.var (base + 3))),
     (base + 5, .mul (.var (base + 4)) (.var (base + 1))),
     (rOut, .add (.var rOut) (.var (base + 5))),
     (base + 1, .mul (.var (base + 1)) (.const ((2 * C : ℕ) : ℤ))),
     (base, .add (.var base) (.const 1))]
  have hStep : ∀ env i (hlt : i < a),
      env rPx = valOfPt x → env rPy = valOfPt y →
      env base = valOfNat i → env (base + 1) = valOfNat ((2 * C) ^ i) →
      env rOut = valOfNat (partKey i) →
      let xi := x ⟨i, hlt⟩
      let yi := y ⟨i, hlt⟩
      let e1 := envSet env (base + 2) (valOfNat xi)
      let e2 := envSet e1 (base + 3) (valOfNat yi)
      let e3 := envSet e2 (base + 4) (valOfNat (xi + yi))
      let e4 := envSet e3 (base + 5) (valOfNat ((xi + yi) * (2 * C) ^ i))
      let e5 := envSet e4 rOut (valOfNat (partKey (i + 1)))
      let e6 := envSet e5 (base + 1) (valOfNat ((2 * C) ^ (i + 1)))
      (evalAssigns env bodyList).1 = envSet e6 base (valOfNat (i + 1)) ∧
      (evalAssigns env bodyList).2 ≤ 62 * (a + 2) * (C + 2) ^ 2 := by
    intro env i hlt hLx hLy hI hP hO
    set xi := x ⟨i, hlt⟩
    set yi := y ⟨i, hlt⟩
    have hg1 := evalExpr_get env rPx base (by rw [hLx, valOfPt_eq_arr]) hI
    rw [valOfPt_getD x i hlt, ← valOfPt_eq_arr] at hg1
    set e1 := envSet env (base + 2) (valOfNat xi)
    have hg2 := evalExpr_get e1 rPy base
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rPy ≠ base + 2), hLy, valOfPt_eq_arr])
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : base ≠ base + 2), hI])
    rw [valOfPt_getD y i hlt, ← valOfPt_eq_arr] at hg2
    set e2 := envSet e1 (base + 3) (valOfNat yi)
    have hsum := evalExpr_add_nat e2 (base + 2) (base + 3)
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 2 ≠ base + 3), envSet_self])
      (by dsimp only [e2]; rw [envSet_self])
    set e3 := envSet e2 (base + 4) (valOfNat (xi + yi))
    have hmul1 := evalExpr_mul_nat e3 (base + 4) (base + 1)
      (by dsimp only [e3]; rw [envSet_self])
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ base + 4),
          envSet_ne _ (by omega : base + 1 ≠ base + 3),
          envSet_ne _ (by omega : base + 1 ≠ base + 2), hP])
    set e4 := envSet e3 (base + 5) (valOfNat ((xi + yi) * (2 * C) ^ i))
    have hadd1 := evalExpr_add_nat e4 rOut (base + 5)
      (by dsimp only [e4, e3, e2, e1]; rw [envSet_ne _ (by omega : rOut ≠ base + 5),
          envSet_ne _ (by omega : rOut ≠ base + 4), envSet_ne _ (by omega : rOut ≠ base + 3),
          envSet_ne _ (by omega : rOut ≠ base + 2), hO])
      (by dsimp only [e4]; rw [envSet_self])
    have hpSucc : partKey i + (xi + yi) * (2 * C) ^ i = partKey (i + 1) := by
      simp only [partKey, Finset.sum_range_succ, hlt, ↓reduceDIte, xi, yi]
    rw [hpSucc] at hadd1
    set e5 := envSet e4 rOut (valOfNat (partKey (i + 1)))
    have hmul2 := evalExpr_mul_const_nat e5 (base + 1) (2 * C)
      (by dsimp only [e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ rOut),
          envSet_ne _ (by omega : base + 1 ≠ base + 5), envSet_ne _ (by omega : base + 1 ≠ base + 4),
          envSet_ne _ (by omega : base + 1 ≠ base + 3),
          envSet_ne _ (by omega : base + 1 ≠ base + 2), hP])
    rw [← pow_succ] at hmul2
    set e6 := envSet e5 (base + 1) (valOfNat ((2 * C) ^ (i + 1)))
    have hadd2 := evalExpr_add_one e6 base
      (by dsimp only [e6, e5, e4, e3, e2, e1]; rw [envSet_ne _ (by omega : base ≠ base + 1),
          envSet_ne _ (by omega : base ≠ rOut), envSet_ne _ (by omega : base ≠ base + 5),
          envSet_ne _ (by omega : base ≠ base + 4), envSet_ne _ (by omega : base ≠ base + 3),
          envSet_ne _ (by omega : base ≠ base + 2), hI])
    simp only [bodyList]
    rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hsum,
      evalAssigns_cons_eq hmul1, evalAssigns_cons_eq hadd1, evalAssigns_cons_eq hmul2,
      evalAssigns_singleton_eq hadd2]
    refine ⟨rfl, ?_⟩
    have hblx : (valOfPt x).bitLen ≤ 1 + a * (C + 3) :=
      le_trans (bitLen_valOfPt_le (fun j => le_of_lt (hx j)))
        (by have := nat_size_le_self' C; have := Nat.mul_le_mul_left a (by omega : C.size + 3 ≤ C + 3); omega)
    have hbly : (valOfPt y).bitLen ≤ 1 + a * (C + 3) :=
      le_trans (bitLen_valOfPt_le (fun j => le_of_lt (hy j)))
        (by have := nat_size_le_self' C; have := Nat.mul_le_mul_left a (by omega : C.size + 3 ≤ C + 3); omega)
    have hsi : i.size ≤ a := le_trans (nat_size_mono' (le_of_lt hlt)) (nat_size_le_self' a)
    have hsx : xi.size ≤ C := le_trans (nat_size_mono' (le_of_lt (hx ⟨i, hlt⟩))) (nat_size_le_self' C)
    have hsy : yi.size ≤ C := le_trans (nat_size_mono' (le_of_lt (hy ⟨i, hlt⟩))) (nat_size_le_self' C)
    have hs2C : (2 * C).size ≤ 2 * C := nat_size_le_self' (2 * C)
    have hsSum : (xi + yi).size ≤ 2 * C := by
      have : xi + yi ≤ 2 * C := by have := hx ⟨i, hlt⟩; have := hy ⟨i, hlt⟩; omega
      exact le_trans (nat_size_mono' this) hs2C
    have hsPow : ((2 * C) ^ i).size ≤ 2 * a * C + 1 := by
      have h1 := nat_size_pow_le (2 * C) i
      have h2 : i * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul (le_of_lt hlt) hs2C
      have h3 : a * (2 * C) = 2 * a * C := by ring
      omega
    have hsTerm : ((xi + yi) * (2 * C) ^ i).size ≤ 2 * a * C + 2 * C + 1 := by
      have := nat_size_mul_le' (xi + yi) ((2 * C) ^ i); omega
    have hsKey : (partKey i).size ≤ 2 * a * C + 1 := by
      have h1 := nat_size_mono' (le_of_lt (hpart_lt i (le_of_lt hlt)))
      have h2 := nat_size_pow_le (2 * C) a
      have h3 : a * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul_left a hs2C
      have h4 : a * (2 * C) = 2 * a * C := by ring
      omega
    have hM1 : ((xi + yi).size + 2) * (((2 * C) ^ i).size + 2) ≤ 6 * (a + 2) * (C + 2) ^ 2 := by
      have hL : (xi + yi).size + 2 ≤ 2 * (C + 2) := by omega
      have hR : ((2 * C) ^ i).size + 2 ≤ 3 * (a + 2) * (C + 2) := by
        have : 2 * a * C + 3 ≤ 3 * (a + 2) * (C + 2) := by clear * -; ring_nf; omega
        omega
      calc ((xi + yi).size + 2) * (((2 * C) ^ i).size + 2)
          ≤ (2 * (C + 2)) * (3 * (a + 2) * (C + 2)) := Nat.mul_le_mul hL hR
        _ = 6 * (a + 2) * (C + 2) ^ 2 := by ring
    have hM2 : (((2 * C) ^ i).size + 2) * ((2 * C).size + 2) ≤ 6 * (a + 2) * (C + 2) ^ 2 := by
      have hL : ((2 * C) ^ i).size + 2 ≤ 3 * (a + 2) * (C + 2) := by
        have : 2 * a * C + 3 ≤ 3 * (a + 2) * (C + 2) := by clear * -; ring_nf; omega
        omega
      have hR : (2 * C).size + 2 ≤ 2 * (C + 2) := by omega
      calc (((2 * C) ^ i).size + 2) * ((2 * C).size + 2)
          ≤ (3 * (a + 2) * (C + 2)) * (2 * (C + 2)) := Nat.mul_le_mul hL hR
        _ = 6 * (a + 2) * (C + 2) ^ 2 := by ring
    have hAC : a * C ≤ (a + 2) * (C + 2) ^ 2 := by
      have : C ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      exact Nat.mul_le_mul (by omega) this
    have hA1 : a * (C + 3) ≤ 2 * (a + 2) * (C + 2) ^ 2 := by
      have : C + 3 ≤ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
      calc a * (C + 3) ≤ (a + 2) * (2 * (C + 2) ^ 2) := Nat.mul_le_mul (by omega) this
        _ = 2 * (a + 2) * (C + 2) ^ 2 := by ring
    have hA2 : a + 2 ≤ (a + 2) * (C + 2) ^ 2 := Nat.le_mul_of_pos_right _ (by clear * -; ring_nf; omega)
    have hA3 : C + 2 ≤ (a + 2) * (C + 2) ^ 2 := by
      have : C + 2 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      exact le_trans this (Nat.le_mul_of_pos_left _ (by omega))
    have hA0 : 8 ≤ (a + 2) * (C + 2) ^ 2 := by
      have : 2 * 4 ≤ (a + 2) * (C + 2) ^ 2 := Nat.mul_le_mul (by omega) (by clear * -; ring_nf; omega)
      omega
    simp only [bitLen_valOfNat]
    have h62 : 62 * (a + 2) * (C + 2) ^ 2 = 62 * ((a + 2) * (C + 2) ^ 2) := by ring
    have h6 : 6 * (a + 2) * (C + 2) ^ 2 = 6 * ((a + 2) * (C + 2) ^ 2) := by ring
    have h2' : 2 * (a + 2) * (C + 2) ^ 2 = 2 * ((a + 2) * (C + 2) ^ 2) := by ring
    linarith only [hblx, hbly, hsi, hsx, hsy, hs2C, hsSum, hsPow, hsTerm, hsKey,
      hM1, hM2, hAC, hA1, hA2, hA3, hA0, h62, h6, h2']
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rA)) (seqAssigns bodyList) Inv V
    (fun env => (evalAssigns env bodyList).2)
    (64 * (a + 2) * (C + 2) ^ 2)
    (5 * a + 17)
    (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLA, hLx, hLy, i, hi, hI, hP, hO⟩, hcond⟩ rfl _
      have hlt : i < a := by
        rw [(evalExpr_eLt_nat env base rA hI hLA).1] at hcond
        exact of_decide_eq_true hcond
      rw [(hStep env i hlt hLx hLy hI hP hO).1]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ (by omega : rA ≠ base + 1),
          envSet_ne _ hOutA.symm, envSet_ne _ (by omega : rA ≠ base + 5),
          envSet_ne _ (by omega : rA ≠ base + 4), envSet_ne _ (by omega : rA ≠ base + 3),
          envSet_ne _ (by omega : rA ≠ base + 2), hLA],
        by simp [envSet_ne _ (by omega : rPx ≠ base), envSet_ne _ (by omega : rPx ≠ base + 1),
          envSet_ne _ hOutPx.symm, envSet_ne _ (by omega : rPx ≠ base + 5),
          envSet_ne _ (by omega : rPx ≠ base + 4), envSet_ne _ (by omega : rPx ≠ base + 3),
          envSet_ne _ (by omega : rPx ≠ base + 2), hLx],
        by simp [envSet_ne _ (by omega : rPy ≠ base), envSet_ne _ (by omega : rPy ≠ base + 1),
          envSet_ne _ hOutPy.symm, envSet_ne _ (by omega : rPy ≠ base + 5),
          envSet_ne _ (by omega : rPy ≠ base + 4), envSet_ne _ (by omega : rPy ≠ base + 3),
          envSet_ne _ (by omega : rPy ≠ base + 2), hLy],
        i + 1, by omega, by simp, by simp,
        by simp [envSet_ne _ (by omega : rOut ≠ base), envSet_ne _ (by omega : rOut ≠ base + 1)]⟩, ?_⟩
      simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega) (fun _ _ => le_rfl))
    (by
      rintro env ⟨hLA, hLx, hLy, i, hi, hI, hP, hO⟩ hcond
      have hlt : i < a := by
        rw [(evalExpr_eLt_nat env base rA hI hLA).1] at hcond
        exact of_decide_eq_true hcond
      have hguard := evalExpr_eLt_nat_cost_le env base rA hI hLA hi
      have hsa := nat_size_le_self' a
      have hc := (hStep env i hlt hLx hLy hI hP hO).2
      have hG : 5 * a + 17 ≤ 2 * ((a + 2) * (C + 2) ^ 2) := by
        have h4 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
        have : 8 * (a + 2) ≤ 2 * ((a + 2) * (C + 2) ^ 2) := by
          calc 8 * (a + 2) = 2 * ((a + 2) * 4) := by ring
            _ ≤ 2 * ((a + 2) * (C + 2) ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h4)
        omega
      have h62 : 62 * (a + 2) * (C + 2) ^ 2 = 62 * ((a + 2) * (C + 2) ^ 2) := by ring
      have h64 : 64 * (a + 2) * (C + 2) ^ 2 = 64 * ((a + 2) * (C + 2) ^ 2) := by ring
      linarith only [hguard, hsa, hc, hG, h62, h64])
    (by
      rintro env ⟨hLA, _, _, i, hi, hI, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rA hI hLA hi
      have hsa := nat_size_le_self' a
      omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rOut, .const 0), (base, .const 0), (base + 1, .const 1)] _)
    hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLx, hLy⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env),
      evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq (evalExpr_const_one _)]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 1), envSet_ne _ (by omega : rA ≠ base),
        envSet_ne _ hOutA.symm, hLA],
      by simp [envSet_ne _ (by omega : rPx ≠ base + 1), envSet_ne _ (by omega : rPx ≠ base),
        envSet_ne _ hOutPx.symm, hLx],
      by simp [envSet_ne _ (by omega : rPy ≠ base + 1), envSet_ne _ (by omega : rPy ≠ base),
        envSet_ne _ hOutPy.symm, hLy],
      0, Nat.zero_le a, by simp, by simp,
      by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ (by omega : rOut ≠ base), partKey]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLA, _, _, i, hi, hI, _, hO⟩, hcond⟩ _ _
    have hnlt : ¬ i < a := by
      rw [(evalExpr_eLt_nat env₂ base rA hI hLA).1] at hcond
      exact of_decide_eq_false hcond
    have hia : i = a := by omega
    subst hia
    rw [hO, hpart_full]
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_const_zero env),
      evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq (evalExpr_const_one _)]
    simp only [V, envSet_ne _ (by omega : base ≠ base + 1), envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have h1 : a * (64 * (a + 2) * (C + 2) ^ 2) ≤ 64 * (a + 2) ^ 2 * (C + 2) ^ 2 := by
      calc a * (64 * (a + 2) * (C + 2) ^ 2)
          ≤ (a + 2) * (64 * (a + 2) * (C + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 64 * (a + 2) ^ 2 * (C + 2) ^ 2 := by ring
    have h2 : 5 * a + 28 ≤ 6 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
      have ha : a + 2 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hc : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      have : 24 * (a + 2) ≤ 6 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
        calc 24 * (a + 2) = 6 * ((a + 2) * 4) := by ring
          _ ≤ 6 * ((a + 2) ^ 2 * (C + 2) ^ 2) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul ha hc)
      omega
    have h64 : 64 * (a + 2) ^ 2 * (C + 2) ^ 2 = 64 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
    have h70 : 70 * (a + 2) ^ 2 * (C + 2) ^ 2 = 70 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
    linarith only [h1, h2, h64, h70]

/-- Compute `mex used` into `rOut` from `env rUsed = valOfList valOfNat used`.
Modifies `rOut` and `base .. base + 4`. -/
def progMex (rUsed rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(base, .len (.var rUsed)), (rOut, .const 0), (base + 1, .const 0)])
    (.while (eEq0 (.var (base + 1)))
      (.seq (.seq (seqAssigns [(base + 2, .const 0), (base + 3, .const 0)])
          (.while (eLt (.var (base + 3)) (.var base))
            (.seq (.assign (base + 4) (.get (.var rUsed) (.var (base + 3))))
              (.seq (.ite (.eq (.var (base + 4)) (.var rOut)) (.assign (base + 2) (.const 1)) .skip)
                (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
        (.ite (eEq0 (.var (base + 2)))
          (.assign (base + 1) (.const 1))
          (.assign rOut (.add (.var rOut) (.const 1))))))

lemma progMex_mods (rUsed rOut base : ℕ) :
    (progMex rUsed rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 5)) := by
  intro r hr
  simp only [progMex, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty, or_false] at hr ⊢
  omega

theorem progMex_spec (rUsed rOut base : ℕ)
    (hUsed : rUsed < base) (hOut : rOut < base) (hOutUsed : rOut ≠ rUsed)
    (used : List ℕ) (U : ℕ) (hU : ∀ u ∈ used, u ≤ U) :
    DetSpec (progMex rUsed rOut base)
      (fun env => env rUsed = valOfList valOfNat used)
      (fun _ env' => env' rOut = valOfNat (mex used))
      (fun _ => 24 * (used.length + 2) ^ 3 * (U + 3)) := by
  set L := used.length
  have hbl_used : (valOfList valOfNat used).bitLen ≤ 1 + L * (U + 3) := by
    have h1 := bitLen_list_nat_le used U hU
    change (valOfList valOfNat used).bitLen ≤ 1 + L * (U.size + 3) at h1
    have h2 : L * (U.size + 3) ≤ L * (U + 3) := Nat.mul_le_mul_left L (by have := nat_size_le_self' U; omega)
    omega
  have hmex_le : mex used ≤ L := mex_le_length used
  -- Inner membership scan for a candidate `c ≤ L`
  have hScan : ∀ c ≤ L,
      DetSpec
        (.seq (seqAssigns [(base + 2, .const 0), (base + 3, .const 0)])
          (.while (eLt (.var (base + 3)) (.var base))
            (.seq (.assign (base + 4) (.get (.var rUsed) (.var (base + 3))))
              (.seq (.ite (.eq (.var (base + 4)) (.var rOut)) (.assign (base + 2) (.const 1)) .skip)
                (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
        (fun env => env rUsed = valOfList valOfNat used ∧ env base = valOfNat L ∧
          env rOut = valOfNat c ∧ env (base + 1) = valOfNat 0)
        (fun _ env' => env' rUsed = valOfList valOfNat used ∧ env' base = valOfNat L ∧
          env' rOut = valOfNat c ∧ env' (base + 1) = valOfNat 0 ∧
          env' (base + 2) = valOfNat (if c ∈ used then 1 else 0))
        (fun _ => 14 * (L + 2) ^ 2 * (U + 3)) := by
    intro c hc
    set InvIn : (ℕ → Val) → Prop := fun env =>
      env rUsed = valOfList valOfNat used ∧ env base = valOfNat L ∧
      env rOut = valOfNat c ∧ env (base + 1) = valOfNat 0 ∧
      ∃ j ≤ L, env (base + 3) = valOfNat j ∧
        env (base + 2) = valOfNat (if c ∈ used.take j then 1 else 0)
    set VIn : (ℕ → Val) → ℕ := fun env =>
      match natOfVal (env (base + 3)) with
      | some j => L - j
      | none => 0
    have hInBody : DetSpec
        (.seq (.assign (base + 4) (.get (.var rUsed) (.var (base + 3))))
          (.seq (.ite (.eq (.var (base + 4)) (.var rOut)) (.assign (base + 2) (.const 1)) .skip)
            (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))
        (fun env => InvIn env ∧ (evalExpr env (eLt (.var (base + 3)) (.var base))).1.toBool = true)
        (fun env env' => InvIn env' ∧ VIn env' < VIn env)
        (fun _ => 8 * (L + 2) * (U + 3)) := by
      intro env ⟨⟨hLU, hLL, hLO, hLF, j, hj, hJ, hH⟩, hcond⟩
      have hlt : j < L := by
        rw [(evalExpr_eLt_nat env (base + 3) base hJ hLL).1] at hcond
        exact of_decide_eq_true hcond
      set vj := used[j]'hlt
      have hvj_le : vj ≤ U := hU vj (List.getElem_mem hlt)
      have htake : used.take (j + 1) = used.take j ++ [vj] := List.take_succ_eq_append_getElem hlt
      let M1 : (ℕ → Val) → Prop := fun e =>
        e rUsed = valOfList valOfNat used ∧ e base = valOfNat L ∧ e rOut = valOfNat c ∧
        e (base + 1) = valOfNat 0 ∧ e (base + 3) = valOfNat j ∧
        e (base + 2) = valOfNat (if c ∈ used.take j then 1 else 0) ∧ e (base + 4) = valOfNat vj
      let M2 : (ℕ → Val) → Prop := fun e =>
        e rUsed = valOfList valOfNat used ∧ e base = valOfNat L ∧ e rOut = valOfNat c ∧
        e (base + 1) = valOfNat 0 ∧ e (base + 3) = valOfNat j ∧
        e (base + 2) = valOfNat (if c ∈ used.take (j + 1) then 1 else 0)
      have hIte : DetSpec (.ite (.eq (.var (base + 4)) (.var rOut)) (.assign (base + 2) (.const 1)) .skip)
          M1 (fun _ e' => M2 e') (fun _ => 2 * (U + 2) + 2 * (L + 2) + 5) := by
        refine detSpec_ite_const (Bt := 3) (Bf := 1)
          (detSpec_weaken (detSpec_assign (base + 2) (.const 1) _) (fun _ _ => trivial) (by
            rintro e e' ⟨⟨hU1, hL1, hO1, hF1, hJ1, hH1, hV1⟩, hcond⟩ rfl _
            have hvc : vj = c := by
              rw [evalExpr_eq_nat_val e (base + 4) rOut hV1 hO1] at hcond
              by_contra hne; simp [hne, valOfNat] at hcond
            have hmem : c ∈ used.take (j + 1) := by rw [htake]; simp [hvc]
            rw [evalExpr_const_one]
            exact ⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 2), hU1],
              by simp [hL1],
              by simp [envSet_ne _ (by omega : rOut ≠ base + 2), hO1],
              by simp [hF1],
              by simp [hJ1],
              by simp [hmem]⟩) (fun _ _ => by rw [evalExpr_const_one]))
          (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
            rintro e e' ⟨⟨hU1, hL1, hO1, hF1, hJ1, hH1, hV1⟩, hcond⟩ hEq _
            subst e'
            have hvc : vj ≠ c := by
              rw [evalExpr_eq_nat_val e (base + 4) rOut hV1 hO1] at hcond
              intro heq; simp [heq, valOfNat] at hcond
            have hiff : (c ∈ used.take (j + 1)) ↔ (c ∈ used.take j) := by
              rw [htake]; simp [Ne.symm hvc]
            exact ⟨hU1, hL1, hO1, hF1, hJ1, by simpa [hiff] using hH1⟩) (fun _ _ => le_rfl))
          (by
            rintro e ⟨_, _, hO1, _, _, _, hV1⟩
            rw [evalExpr_eq_nat_val e (base + 4) rOut hV1 hO1]
            dsimp only
            simp only [bitLen_valOfNat]
            have h1 : vj.size ≤ U := le_trans (nat_size_mono' hvj_le) (nat_size_le_self' U)
            have h2 : c.size ≤ L := le_trans (nat_size_mono' hc) (nat_size_le_self' L)
            omega)
      have hInc : DetSpec (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))
          M2 (fun _ e' => InvIn e' ∧ VIn e' < VIn env) (fun _ => 2 * (L + 2) + 6) := by
        refine detSpec_weaken (detSpec_assign (base + 3) (.add (.var (base + 3)) (.const 1)) M2)
          (fun _ h => h) ?_ ?_
        · rintro e e' ⟨hU1, hL1, hO1, hF1, hJ1, hH1⟩ rfl _
          rw [evalExpr_add_one e (base + 3) hJ1]
          refine ⟨⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 3), hU1],
            by simp [hL1],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 3), hO1],
            by simp [hF1],
            j + 1, by omega, by simp,
            by simp [hH1]⟩, ?_⟩
          simp only [VIn, envSet_self, hJ, natOfVal_valOfNat]; omega
        · rintro e ⟨_, _, _, _, hJ1, _⟩
          rw [evalExpr_add_one e (base + 3) hJ1]
          simp only [bitLen_valOfNat]
          have : j.size ≤ L := le_trans (nat_size_mono' hj) (nat_size_le_self' L)
          omega
      have hTail := detSpec_seq_chain hIte hInc
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn env)
        (B := fun _ => 2 * (U + 2) + 4 * (L + 2) + 12)
        (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
      have hGet : DetSpec (.assign (base + 4) (.get (.var rUsed) (.var (base + 3))))
          (fun e => e = env) (fun _ e₁ => M1 e₁)
          (fun _ => 2 * (1 + L * (U + 3)) + 2 * (L + 2)) := by
        refine detSpec_weaken (detSpec_assign (base + 4) (.get (.var rUsed) (.var (base + 3))) _)
          (fun _ _ => trivial) ?_ ?_
        · rintro e e₁ hEq rfl _
          subst hEq
          have hg := evalExpr_get e rUsed (base + 3) (by rw [hLU, valOfList_eq_arr]) hJ
          have hlt' : j < used.length := hlt
          have hgetD : (used.map valOfNat).getD j (.int 0) = valOfNat vj := by
            simp [List.getD, hlt', vj]
          rw [hgetD, ← valOfList_eq_arr] at hg
          rw [hg]
          exact ⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 4), hLU],
            by simp [hLL],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 4), hLO],
            by simp [hLF],
            by simp [hJ],
            by simp [hH], by simp⟩
        · rintro e hEq
          subst hEq
          have hg := evalExpr_get e rUsed (base + 3) (by rw [hLU, valOfList_eq_arr]) hJ
          rw [← valOfList_eq_arr] at hg
          rw [hg]
          dsimp only
          simp only [bitLen_valOfNat]
          have : j.size ≤ L := le_trans (nat_size_mono' hj) (nat_size_le_self' L)
          omega
      have hFull := detSpec_seq_chain hGet hTail
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn env)
        (B := fun _ => 8 * (L + 2) * (U + 3))
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by clear * -; ring_nf; omega)
      exact hFull env rfl
    have hInLoop := detSpec_while_uniform (eLt (.var (base + 3)) (.var base)) _ InvIn VIn
      (fun _ => 8 * (L + 2) * (U + 3))
      (11 * (L + 2) * (U + 3))
      (5 * L + 17)
      hInBody
      (by
        rintro env ⟨_, hLL, _, _, j, hj, hJ, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le env (base + 3) base hJ hLL hj
        have hsL := nat_size_le_self' L
        have h3 : 3 * (L + 2) ≤ (L + 2) * (U + 3) := by
          calc 3 * (L + 2) = (L + 2) * 3 := by ring
            _ ≤ (L + 2) * (U + 3) := Nat.mul_le_mul_left _ (by omega)
        linarith only [hguard, hsL, h3])
      (by
        rintro env ⟨_, hLL, _, _, j, hj, hJ, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le env (base + 3) base hJ hLL hj
        have hsL := nat_size_le_self' L
        omega)
    refine detSpec_seq (detSpec_seqAssigns [(base + 2, .const 0), (base + 3, .const 0)] _)
      hInLoop ?_ ?_ ?_
    · rintro env env₁ ⟨hLU, hLL, hLO, hLF⟩ rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
      exact ⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 3),
          envSet_ne _ (by omega : rUsed ≠ base + 2), hLU],
        by simp [hLL],
        by simp [envSet_ne _ (by omega : rOut ≠ base + 3),
          envSet_ne _ (by omega : rOut ≠ base + 2), hLO],
        by simp [hLF],
        0, Nat.zero_le L, by simp, by simp⟩
    · rintro env env₁ env₂ _ _ ⟨⟨hLU, hLL, hLO, hLF, j, hj, hJ, hH⟩, hcond⟩ _ _
      have hnlt : ¬ j < L := by
        rw [(evalExpr_eLt_nat env₂ (base + 3) base hJ hLL).1] at hcond
        exact of_decide_eq_false hcond
      have hjL : j = L := by omega
      subst hjL
      rw [List.take_length] at hH
      exact ⟨hLU, hLL, hLO, hLF, hH⟩
    · rintro env env₁ _ rfl _
      rw [evalAssigns_cons_eq (evalExpr_const_zero env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
      simp only [VIn, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
      have h1 : L * (11 * (L + 2) * (U + 3)) ≤ 11 * (L + 2) ^ 2 * (U + 3) := by
        calc L * (11 * (L + 2) * (U + 3))
            ≤ (L + 2) * (11 * (L + 2) * (U + 3)) := Nat.mul_le_mul_right _ (by omega)
          _ = 11 * (L + 2) ^ 2 * (U + 3) := by ring
      have h2 : 5 * L + 23 ≤ 3 * ((L + 2) ^ 2 * (U + 3)) := by
        have h6 : 6 * (L + 2) ≤ (L + 2) ^ 2 * (U + 3) := by
          have hL4 : 2 * (L + 2) ≤ (L + 2) ^ 2 := by clear * -; ring_nf; omega
          calc 6 * (L + 2) = (2 * (L + 2)) * 3 := by ring
            _ ≤ (L + 2) ^ 2 * (U + 3) := Nat.mul_le_mul hL4 (by omega)
        have h12' : 12 ≤ (L + 2) ^ 2 * (U + 3) := by
          have : 4 * 3 ≤ (L + 2) ^ 2 * (U + 3) := Nat.mul_le_mul (by clear * -; ring_nf; omega) (by omega)
          omega
        omega
      have h11 : 11 * (L + 2) ^ 2 * (U + 3) = 11 * ((L + 2) ^ 2 * (U + 3)) := by ring
      have h14 : 14 * (L + 2) ^ 2 * (U + 3) = 14 * ((L + 2) ^ 2 * (U + 3)) := by ring
      linarith only [h1, h2, h11, h14]
  -- Outer loop searching c = 0 .. mex used
  set InvOut : (ℕ → Val) → Prop := fun env =>
    env rUsed = valOfList valOfNat used ∧ env base = valOfNat L ∧
    ∃ c ≤ mex used, ∃ found : Bool,
      env rOut = valOfNat c ∧ env (base + 1) = valOfNat (if found then 1 else 0) ∧
      (found = true → c = mex used)
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 1)), natOfVal (env rOut) with
    | some 0, some c => (mex used - c) + 1
    | _, _ => 0
  have hOutBody : DetSpec
      (.seq (.seq (seqAssigns [(base + 2, .const 0), (base + 3, .const 0)])
          (.while (eLt (.var (base + 3)) (.var base))
            (.seq (.assign (base + 4) (.get (.var rUsed) (.var (base + 3))))
              (.seq (.ite (.eq (.var (base + 4)) (.var rOut)) (.assign (base + 2) (.const 1)) .skip)
                (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
        (.ite (eEq0 (.var (base + 2)))
          (.assign (base + 1) (.const 1))
          (.assign rOut (.add (.var rOut) (.const 1)))))
      (fun env => InvOut env ∧ (evalExpr env (eEq0 (.var (base + 1)))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 18 * (L + 2) ^ 2 * (U + 3)) := by
    intro env ⟨⟨hLU, hLL, c, hc, found, hLO, hLF, hFimp⟩, hcond⟩
    have hf0 : found = false := by
      rw [(evalExpr_eEq0_nat env (base + 1) hLF).1] at hcond
      cases found
      · rfl
      · simp at hcond
    subst hf0
    simp only [Bool.false_eq_true, ↓reduceIte] at hLF
    have h1 := detSpec_weaken (hScan c (le_trans hc hmex_le))
      (Pre' := fun e => e = env)
      (fun _ hEq => by subst hEq; exact ⟨hLU, hLL, hLO, hLF⟩)
      (fun _ _ _ hp _ => hp) (fun _ _ => le_rfl)
    let Mid : (ℕ → Val) → Prop := fun e =>
      e rUsed = valOfList valOfNat used ∧ e base = valOfNat L ∧ e rOut = valOfNat c ∧
      e (base + 1) = valOfNat 0 ∧ e (base + 2) = valOfNat (if c ∈ used then 1 else 0)
    have hDec : DetSpec
        (.ite (eEq0 (.var (base + 2)))
          (.assign (base + 1) (.const 1))
          (.assign rOut (.add (.var rOut) (.const 1))))
        Mid (fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (fun _ => 2 * (L + 2) + 20) := by
      refine detSpec_ite_const (Bt := 3) (Bf := 2 * (L + 2) + 6)
        (detSpec_weaken (detSpec_assign (base + 1) (.const 1) _) (fun _ _ => trivial) (by
          rintro e e' ⟨⟨hU1, hL1, hO1, hF1, hH1⟩, hcnd⟩ rfl _
          have hnotmem : c ∉ used := by
            rw [(evalExpr_eEq0_nat e (base + 2) hH1).1] at hcnd
            intro hm; simp [hm] at hcnd
          have hceq : c = mex used := by
            by_contra hne
            exact hnotmem (mem_of_lt_mex used (by omega))
          rw [evalExpr_const_one]
          refine ⟨⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 1), hU1],
            by simp [hL1],
            c, hc, true, by simp [envSet_ne _ (by omega : rOut ≠ base + 1), hO1],
            by simp, fun _ => hceq⟩, ?_⟩
          simp only [VOut, envSet_self, hLF, hLO, natOfVal_valOfNat]; omega)
          (fun _ _ => by rw [evalExpr_const_one]))
        (detSpec_weaken (detSpec_assign rOut (.add (.var rOut) (.const 1)) _) (fun _ _ => trivial) (by
          rintro e e' ⟨⟨hU1, hL1, hO1, hF1, hH1⟩, hcnd⟩ rfl _
          have hmem : c ∈ used := by
            rw [(evalExpr_eEq0_nat e (base + 2) hH1).1] at hcnd
            by_contra hnm; simp [hnm] at hcnd
          have hclt : c < mex used := by
            by_contra hge
            have hceq : c = mex used := by omega
            exact mex_not_mem used (hceq ▸ hmem)
          rw [evalExpr_add_one e rOut hO1]
          refine ⟨⟨by simp [envSet_ne _ hOutUsed.symm, hU1],
            by simp [envSet_ne _ (by omega : base ≠ rOut), hL1],
            c + 1, by omega, false, by simp,
            by simp [envSet_ne _ (by omega : base + 1 ≠ rOut), hF1],
            fun h => nomatch h⟩, ?_⟩
          simp only [VOut, envSet_ne _ (by omega : base + 1 ≠ rOut), hF1, envSet_self,
            hLF, hLO, natOfVal_valOfNat]; omega)
          (fun e ⟨⟨_, _, hO1, _, _⟩, _⟩ => by
            rw [evalExpr_add_one e rOut hO1]
            simp only [bitLen_valOfNat]
            have : c.size ≤ L := le_trans (nat_size_mono' (le_trans hc hmex_le)) (nat_size_le_self' L)
            omega))
        (by
          rintro e ⟨_, _, _, _, hH1⟩
          rw [(evalExpr_eEq0_nat e (base + 2) hH1).2]
          simp only [bitLen_valOfNat]
          have h1 : (if c ∈ used then 1 else 0).size ≤ 1 := by
            split_ifs <;> decide
          have hmax : max 3 (2 * (L + 2) + 6) = 2 * (L + 2) + 6 := Nat.max_eq_right (by omega)
          omega)
    have hFull := detSpec_seq_chain h1 hDec
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 18 * (L + 2) ^ 2 * (U + 3))
      (fun _ _ _ _ _ hp _ => hp)
      (fun _ _ _ _ => by
        have h1 : L + 2 ≤ (L + 2) ^ 2 * (U + 3) := by
          have : L + 2 ≤ (L + 2) ^ 2 := by clear * -; ring_nf; omega
          exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
        have h0 : 12 ≤ (L + 2) ^ 2 * (U + 3) := by
          have : 4 * 3 ≤ (L + 2) ^ 2 * (U + 3) := Nat.mul_le_mul (by clear * -; ring_nf; omega) (by omega)
          omega
        have h14 : 14 * (L + 2) ^ 2 * (U + 3) = 14 * ((L + 2) ^ 2 * (U + 3)) := by ring
        have h18 : 18 * (L + 2) ^ 2 * (U + 3) = 18 * ((L + 2) ^ 2 * (U + 3)) := by ring
        linarith only [h1, h0, h14, h18])
    exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (eEq0 (.var (base + 1))) _ InvOut VOut
    (fun _ => 18 * (L + 2) ^ 2 * (U + 3))
    (19 * (L + 2) ^ 2 * (U + 3))
    12
    hOutBody
    (by
      rintro env ⟨_, _, _, _, found, _, hLF, _⟩ _
      rw [(evalExpr_eEq0_nat env (base + 1) hLF).2]
      simp only [bitLen_valOfNat]
      have h1 : (if found then 1 else 0).size ≤ 1 := by cases found <;> decide
      have h0 : 12 ≤ (L + 2) ^ 2 * (U + 3) := by
        have : 4 * 3 ≤ (L + 2) ^ 2 * (U + 3) := Nat.mul_le_mul (by clear * -; ring_nf; omega) (by omega)
        omega
      have h18 : 18 * (L + 2) ^ 2 * (U + 3) = 18 * ((L + 2) ^ 2 * (U + 3)) := by ring
      have h19 : 19 * (L + 2) ^ 2 * (U + 3) = 19 * ((L + 2) ^ 2 * (U + 3)) := by ring
      linarith only [h1, h0, h18, h19])
    (by
      rintro env ⟨_, _, _, _, found, _, hLF, _⟩ _
      rw [(evalExpr_eEq0_nat env (base + 1) hLF).2]
      simp only [bitLen_valOfNat]
      have h1 : (if found then 1 else 0).size ≤ 1 := by cases found <;> decide
      omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(base, .len (.var rUsed)), (rOut, .const 0), (base + 1, .const 0)] _)
    hOutLoop ?_ ?_ ?_
  · rintro env env₁ hLU rfl _
    have hlen := evalExpr_len env rUsed (by rw [hLU, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq hlen, evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rUsed ≠ base + 1), envSet_ne _ hOutUsed.symm,
        envSet_ne _ (by omega : rUsed ≠ base), hLU],
      by simp [envSet_ne _ (by omega : base ≠ rOut), L],
      0, Nat.zero_le _, false, by simp [envSet_ne _ (by omega : rOut ≠ base + 1)], by simp,
      fun h => nomatch h⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, _, c, _, found, hLO, hLF, hFimp⟩, hcond⟩ _ _
    have hf1 : found = true := by
      rw [(evalExpr_eEq0_nat env₂ (base + 1) hLF).1] at hcond
      cases found
      · simp at hcond
      · rfl
    rw [hLO, hFimp hf1]
  · rintro env env₁ hLU rfl _
    have hlen := evalExpr_len env rUsed (by rw [hLU, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq hlen, evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [VOut, envSet_self, envSet_ne _ (by omega : rOut ≠ base + 1), natOfVal_valOfNat,
      Nat.sub_zero]
    have h1 : (mex used + 1) * (19 * (L + 2) ^ 2 * (U + 3)) ≤ 19 * (L + 2) ^ 3 * (U + 3) := by
      calc (mex used + 1) * (19 * (L + 2) ^ 2 * (U + 3))
          ≤ (L + 2) * (19 * (L + 2) ^ 2 * (U + 3)) := Nat.mul_le_mul_right _ (by omega)
        _ = 19 * (L + 2) ^ 3 * (U + 3) := by ring
    have h2 : L * (U + 3) ≤ (L + 2) ^ 3 * (U + 3) := by
      have : L ≤ (L + 2) ^ 3 := by clear * -; ring_nf; omega
      exact Nat.mul_le_mul_right _ this
    have h0 : 24 ≤ (L + 2) ^ 3 * (U + 3) := by
      have : 8 * 3 ≤ (L + 2) ^ 3 * (U + 3) := Nat.mul_le_mul (by clear * -; ring_nf; omega) (by omega)
      omega
    have h19 : 19 * (L + 2) ^ 3 * (U + 3) = 19 * ((L + 2) ^ 3 * (U + 3)) := by ring
    have h24 : 24 * (L + 2) ^ 3 * (U + 3) = 24 * ((L + 2) ^ 3 * (U + 3)) := by ring
    linarith only [hbl_used, h1, h2, h0, h19, h24]

/-- Compute `valOfList valOfNat (greedyColorLeftList C a R)` into `rOut` from `a`, `R`, and the
precomputed base-`C` point table `valOfPts C a R` in `rPts`. Modifies `rOut` and
`base .. base + 12`. -/
def progGreedyColorLeft (rA rR rPts rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (base, .const 0), (base + 1, .add (.var rA) (.var rA))])
    (.while (eLt (.var base) (.var rR))
      (.seq (seqAssigns [(base + 2, .get (.var rPts) (.var base)),
                         (base + 3, .emptyArr), (base + 4, .const 0)])
        (.seq (.while (eLt (.var (base + 4)) (.var base))
            (.seq (.assign (base + 5) (.get (.var rPts) (.var (base + 4))))
              (.seq (progSqDist rA (base + 2) (base + 5) (base + 6) (base + 8))
                (.seq (.ite (.le (.var (base + 6)) (.var (base + 1)))
                    (seqAssigns [(base + 7, .get (.var rOut) (.var (base + 4))),
                                 (base + 3, .push (.var (base + 3)) (.var (base + 7)))])
                    .skip)
                  (.assign (base + 4) (.add (.var (base + 4)) (.const 1)))))))
          (.seq (progMex (base + 3) (base + 6) (base + 8))
            (seqAssigns [(rOut, .push (.var rOut) (.var (base + 6))),
                         (base, .add (.var base) (.const 1))])))))

lemma progGreedyColorLeft_mods (rA rR rPts rOut base : ℕ) :
    (progGreedyColorLeft rA rR rPts rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 13)) := by
  intro r hr
  simp only [progGreedyColorLeft, seqAssigns, Stmt.mods, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty,
    or_false] at hr ⊢
  rcases hr with (rfl | rfl | rfl) | h
  · left; rfl
  · right; omega
  · right; omega
  rcases h with (rfl | rfl | rfl) | h
  · right; omega
  · right; omega
  · right; omega
  rcases h with h1 | h
  · rcases h1 with rfl | h1
    · right; omega
    rcases h1 with hsq | h1
    · have := progSqDist_mods rA (base + 2) (base + 5) (base + 6) (base + 8) hsq
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
    rcases h1 with (rfl | rfl) | rfl
    · right; omega
    · right; omega
    · right; omega
  rcases h with hmex | (rfl | rfl)
  · have := progMex_mods (base + 3) (base + 6) (base + 8) hmex
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; right; omega
  · left; rfl
  · right; omega

theorem progGreedyColorLeft_spec (C rA rR rPts rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (hR : rR < base) (hPts : rPts < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR) (hOutPts : rOut ≠ rPts) (a R : ℕ) :
    DetSpec (progGreedyColorLeft rA rR rPts rOut base)
      (fun env => env rA = valOfNat a ∧ env rR = valOfNat R ∧ env rPts = valOfPts C a R)
      (fun _ env' => env' rOut = valOfList valOfNat (greedyColorLeftList C a R))
      (fun _ => 80 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2) := by
  have hbl_pts : (valOfPts C a R).bitLen ≤ 1 + R * (2 + a * (C + 3)) :=
    le_trans (bitLen_valOfPts_le hC) (by
      have := nat_size_le_self' C
      have := Nat.mul_le_mul_left a (by omega : C.size + 3 ≤ C + 3)
      have := Nat.mul_le_mul_left R (by omega : 2 + a * (C.size + 3) ≤ 2 + a * (C + 3))
      omega)
  have hbl_cols : ∀ r ≤ R, (valOfList valOfNat (greedyColorLeftList C a r)).bitLen ≤
      1 + R * (R + 3) := by
    intro r hr
    have h1 := bitLen_list_nat_le (greedyColorLeftList C a r) R
      (fun c hc => le_trans (le_of_lt (greedyColorLeftList_lt_len C a r c hc)) hr)
    rw [greedyColorLeftList_length] at h1
    have h2 : r * (R.size + 3) ≤ R * (R + 3) := Nat.mul_le_mul hr (by have := nat_size_le_self' R; omega)
    omega
  set InvOut : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧ env rR = valOfNat R ∧ env rPts = valOfPts C a R ∧
    env (base + 1) = valOfNat (2 * a) ∧
    ∃ r ≤ R, env base = valOfNat r ∧ env rOut = valOfList valOfNat (greedyColorLeftList C a r)
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some r => R - r
    | none => 0
  have hOutBody : DetSpec
      (.seq (seqAssigns [(base + 2, .get (.var rPts) (.var base)),
                         (base + 3, .emptyArr), (base + 4, .const 0)])
        (.seq (.while (eLt (.var (base + 4)) (.var base))
            (.seq (.assign (base + 5) (.get (.var rPts) (.var (base + 4))))
              (.seq (progSqDist rA (base + 2) (base + 5) (base + 6) (base + 8))
                (.seq (.ite (.le (.var (base + 6)) (.var (base + 1)))
                    (seqAssigns [(base + 7, .get (.var rOut) (.var (base + 4))),
                                 (base + 3, .push (.var (base + 3)) (.var (base + 7)))])
                    .skip)
                  (.assign (base + 4) (.add (.var (base + 4)) (.const 1)))))))
          (.seq (progMex (base + 3) (base + 6) (base + 8))
            (seqAssigns [(rOut, .push (.var rOut) (.var (base + 6))),
                         (base, .add (.var base) (.const 1))]))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var base) (.var rR))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 75 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by
    intro env ⟨⟨hLA, hLR, hLPts, hL2A, r, hr, hI, hO⟩, hcond⟩
    have hlt : r < R := by
      rw [(evalExpr_eLt_nat env base rR hI hLR).1] at hcond
      exact of_decide_eq_true hcond
    set cols := greedyColorLeftList C a r
    have hcols_len : cols.length = r := greedyColorLeftList_length C a r
    let usedUpTo : ℕ → List ℕ := fun j =>
      (List.range j).filterMap fun r' =>
        if sqDist (ptOf C a r) (ptOf C a r') ≤ 2 * a then cols[r']? else none
    have hused_len : ∀ j ≤ r, (usedUpTo j).length ≤ j := by
      intro j _
      have hgen : ∀ (l : List ℕ) (f : ℕ → Option ℕ), (l.filterMap f).length ≤ l.length := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.length_cons]
          cases f x with
          | none => exact le_trans ih (Nat.le_succ _)
          | some _ => simp; omega
      exact le_trans (hgen _ _) (by simp)
    have hused_le_R : ∀ j ≤ r, ∀ u ∈ usedUpTo j, u ≤ R := by
      intro j _ u hu
      simp only [usedUpTo, List.mem_filterMap, List.mem_range] at hu
      obtain ⟨r', _, hsome⟩ := hu
      split_ifs at hsome with hsd
      exact le_trans (le_of_lt (greedyColorLeftList_lt_len C a r u (List.mem_of_getElem? hsome))) hr
    have hbl_used : ∀ j ≤ r, (valOfList valOfNat (usedUpTo j)).bitLen ≤ 1 + R * (R + 3) := by
      intro j hj
      have h1 := bitLen_list_nat_le (usedUpTo j) R (hused_le_R j hj)
      have h2 := hused_len j hj
      have h3 : (usedUpTo j).length * (R.size + 3) ≤ R * (R + 3) :=
        Nat.mul_le_mul (by omega) (by have := nat_size_le_self' R; omega)
      omega
    -- Inner loop invariant
    set InvIn : (ℕ → Val) → Prop := fun e =>
      e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
      e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
      e rOut = valOfList valOfNat cols ∧ e (base + 2) = valOfPt (ptOf C a r) ∧
      ∃ j ≤ r, e (base + 4) = valOfNat j ∧ e (base + 3) = valOfList valOfNat (usedUpTo j)
    set VIn : (ℕ → Val) → ℕ := fun e =>
      match natOfVal (e (base + 4)) with
      | some j => r - j
      | none => 0
    have hInBody : DetSpec
        (.seq (.assign (base + 5) (.get (.var rPts) (.var (base + 4))))
          (.seq (progSqDist rA (base + 2) (base + 5) (base + 6) (base + 8))
            (.seq (.ite (.le (.var (base + 6)) (.var (base + 1)))
                (seqAssigns [(base + 7, .get (.var rOut) (.var (base + 4))),
                             (base + 3, .push (.var (base + 3)) (.var (base + 7)))])
                .skip)
              (.assign (base + 4) (.add (.var (base + 4)) (.const 1))))))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 4)) (.var base))).1.toBool = true)
        (fun e e' => InvIn e' ∧ VIn e' < VIn e)
        (fun _ => 55 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2) := by
      intro e0 ⟨⟨hA0, hR0, hP0, h2A0, hI0, hO0, hPx0, j, hj, hJ0, hU0⟩, hcnd0⟩
      have hjlt : j < r := by
        rw [(evalExpr_eLt_nat e0 (base + 4) base hJ0 hI0).1] at hcnd0
        exact of_decide_eq_true hcnd0
      have hjR : j < R := lt_trans hjlt hlt
      have hjc : j < cols.length := by omega
      set sd := sqDist (ptOf C a r) (ptOf C a j)
      have hsd_le : sd ≤ a * C ^ 2 := by
        unfold sd sqDist
        have h1 : ∑ i : Fin a, ((ptOf C a r i : ℤ) - (ptOf C a j i : ℤ)).natAbs ^ 2 ≤
            ∑ _i : Fin a, C ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := ptOf_lt hC a r i
          have h2 := ptOf_lt hC a j i
          exact Nat.pow_le_pow_left (by omega) 2
        simpa using h1
      let S1 : (ℕ → Val) → Prop := fun e =>
        e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
        e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
        e rOut = valOfList valOfNat cols ∧ e (base + 2) = valOfPt (ptOf C a r) ∧
        e (base + 4) = valOfNat j ∧ e (base + 3) = valOfList valOfNat (usedUpTo j) ∧
        e (base + 5) = valOfPt (ptOf C a j)
      let S2 : (ℕ → Val) → Prop := fun e =>
        e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
        e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
        e rOut = valOfList valOfNat cols ∧ e (base + 2) = valOfPt (ptOf C a r) ∧
        e (base + 4) = valOfNat j ∧ e (base + 3) = valOfList valOfNat (usedUpTo j) ∧
        e (base + 6) = valOfNat sd
      let S3 : (ℕ → Val) → Prop := fun e =>
        e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
        e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
        e rOut = valOfList valOfNat cols ∧ e (base + 2) = valOfPt (ptOf C a r) ∧
        e (base + 4) = valOfNat j ∧ e (base + 3) = valOfList valOfNat (usedUpTo (j + 1))
      have hused_succ : usedUpTo (j + 1) =
          if sd ≤ 2 * a then usedUpTo j ++ [cols[j]'hjc] else usedUpTo j := by
        simp only [usedUpTo, List.range_succ, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.getElem?_eq_getElem hjc, sd]
        split_ifs <;> simp
      have hGetPy : DetSpec (.assign (base + 5) (.get (.var rPts) (.var (base + 4))))
          (fun e => e = e0) (fun _ e₁ => S1 e₁)
          (fun _ => 2 * (1 + R * (2 + a * (C + 3))) + 2 * (R + 2)) := by
        refine detSpec_weaken (detSpec_assign (base + 5) (.get (.var rPts) (.var (base + 4))) _)
          (fun _ _ => trivial) ?_ ?_
        · rintro e e₁ hEq rfl _
          subst hEq
          have hg := evalExpr_get e rPts (base + 4) (by rw [hP0, valOfPts_eq_arr]) hJ0
          rw [valOfPts_getD C a R j hjR, ← valOfPts_eq_arr] at hg
          rw [hg]
          exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 5), hA0],
            by simp [envSet_ne _ (by omega : rR ≠ base + 5), hR0],
            by simp [envSet_ne _ (by omega : rPts ≠ base + 5), hP0],
            by simp [h2A0],
            by simp [hI0],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 5), hO0],
            by simp [hPx0],
            by simp [hJ0],
            by simp [hU0], by simp⟩
        · rintro e hEq; subst hEq
          have hg := evalExpr_get e rPts (base + 4) (by rw [hP0, valOfPts_eq_arr]) hJ0
          rw [← valOfPts_eq_arr] at hg; rw [hg]
          simp only [bitLen_valOfNat]
          have : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjR)) (nat_size_le_self' R)
          omega
      have hSq : DetSpec (progSqDist rA (base + 2) (base + 5) (base + 6) (base + 8))
          S1 (fun _ e₂ => S2 e₂) (fun _ => 45 * (a + 2) ^ 2 * (C + 2) ^ 2) :=
        detSpec_weaken
          (progSqDist_spec rA (base + 2) (base + 5) (base + 6) (base + 8)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (ptOf C a r) (ptOf C a j) (fun i => le_of_lt (ptOf_lt hC a r i))
            (fun i => le_of_lt (ptOf_lt hC a j i)))
          (fun _ h => ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩)
          (fun e e₂ h hSd hfr => by
            have hfr' := frame_of_mods_Ico (progSqDist_mods rA (base + 2) (base + 5) (base + 6) (base + 8)) hfr
            exact ⟨by rw [hfr' rA (by omega) (by omega), h.1],
              by rw [hfr' rR (by omega) (by omega), h.2.1],
              by rw [hfr' rPts (by omega) (by omega), h.2.2.1],
              by rw [hfr' (base + 1) (by omega) (by omega), h.2.2.2.1],
              by rw [hfr' base (by omega) (by omega), h.2.2.2.2.1],
              by rw [hfr' rOut (by omega) (by omega), h.2.2.2.2.2.1],
              by rw [hfr' (base + 2) (by omega) (by omega), h.2.2.2.2.2.2.1],
              by rw [hfr' (base + 4) (by omega) (by omega), h.2.2.2.2.2.2.2.1],
              by rw [hfr' (base + 3) (by omega) (by omega), h.2.2.2.2.2.2.2.2.1], hSd⟩)
          (fun _ _ => le_rfl)
      have hIte : DetSpec
          (.ite (.le (.var (base + 6)) (.var (base + 1)))
            (seqAssigns [(base + 7, .get (.var rOut) (.var (base + 4))),
                         (base + 3, .push (.var (base + 3)) (.var (base + 7)))])
            .skip)
          S2 (fun _ e₃ => S3 e₃) (fun _ => 5 * (R + 2) ^ 2 + 8 * a + 4 * C + 40) := by
        refine detSpec_ite_const (Bt := 4 * (1 + R * (R + 3)) + 4 * (R + 2) + 2) (Bf := 1)
          (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
            rintro e e₃ ⟨⟨hA1, hR1, hP1, h2A1, hI1, hO1, hPx1, hJ1, hU1, hSd1⟩, hcnd⟩ rfl _
            have hle : sd ≤ 2 * a := by
              rw [(evalExpr_le_nat e (base + 6) (base + 1) hSd1 h2A1).1] at hcnd
              exact of_decide_eq_true hcnd
            have hg := evalExpr_get e rOut (base + 4) (by rw [hO1, valOfList_eq_arr]) hJ1
            have hgetD : (cols.map valOfNat).getD j (.int 0) = valOfNat (cols[j]'hjc) := by
              simp [List.getD, hjc]
            rw [hgetD, ← valOfList_eq_arr] at hg
            have hp := evalExpr_push_var (envSet e (base + 7) (valOfNat (cols[j]'hjc))) (base + 3) (base + 7)
              (by rw [envSet_ne _ (by omega : base + 3 ≠ base + 7), hU1, valOfList_eq_arr])
              (by rw [envSet_self])
            have hpushEq : (usedUpTo j).map valOfNat ++ [valOfNat (cols[j]'hjc)] =
                (usedUpTo (j + 1)).map valOfNat := by
              rw [hused_succ, if_pos hle, List.map_append]; rfl
            rw [hpushEq, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp
            rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]
            exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 3), envSet_ne _ (by omega : rA ≠ base + 7), hA1],
              by simp [envSet_ne _ (by omega : rR ≠ base + 3), envSet_ne _ (by omega : rR ≠ base + 7), hR1],
              by simp [envSet_ne _ (by omega : rPts ≠ base + 3), envSet_ne _ (by omega : rPts ≠ base + 7), hP1],
              by simp [h2A1],
              by simp [hI1],
              by simp [envSet_ne _ (by omega : rOut ≠ base + 3), envSet_ne _ (by omega : rOut ≠ base + 7), hO1],
              by simp [hPx1],
              by simp [hJ1],
              by simp⟩) (by
            rintro e ⟨⟨_, _, _, _, _, hO1, _, hJ1, hU1, _⟩, _⟩
            have hg := evalExpr_get e rOut (base + 4) (by rw [hO1, valOfList_eq_arr]) hJ1
            have hgetD : (cols.map valOfNat).getD j (.int 0) = valOfNat (cols[j]'hjc) := by
              simp [List.getD, hjc]
            rw [hgetD, ← valOfList_eq_arr] at hg
            have hp := evalExpr_push_var (envSet e (base + 7) (valOfNat (cols[j]'hjc))) (base + 3) (base + 7)
              (by rw [envSet_ne _ (by omega : base + 3 ≠ base + 7), hU1, valOfList_eq_arr])
              (by rw [envSet_self])
            rw [← valOfList_eq_arr] at hp
            rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]
            dsimp only
            have hblC : (valOfList valOfNat cols).bitLen ≤ 1 + R * (R + 3) := hbl_cols r hr
            have hblU := hbl_used j hj
            have hsj : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjR)) (nat_size_le_self' R)
            have hsc : (cols[j]'hjc).size ≤ R :=
              le_trans (nat_size_mono' (le_trans (le_of_lt (greedyColorLeftList_lt_len C a r _ (List.getElem_mem hjc))) hr))
                (nat_size_le_self' R)
            simp only [bitLen_valOfNat]; omega))
          (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
            rintro e e₃ ⟨⟨hA1, hR1, hP1, h2A1, hI1, hO1, hPx1, hJ1, hU1, hSd1⟩, hcnd⟩ hEq _
            subst e₃
            have hgt : ¬ sd ≤ 2 * a := by
              rw [(evalExpr_le_nat e (base + 6) (base + 1) hSd1 h2A1).1] at hcnd
              exact of_decide_eq_false hcnd
            exact ⟨hA1, hR1, hP1, h2A1, hI1, hO1, hPx1, hJ1, by rw [hused_succ, if_neg hgt]; exact hU1⟩)
            (fun _ _ => le_rfl))
          (by
            rintro e ⟨_, _, _, h2A1, _, _, _, _, _, hSd1⟩
            rw [(evalExpr_le_nat e (base + 6) (base + 1) hSd1 h2A1).2]
            simp only [bitLen_valOfNat]
            have hsd_sz : sd.size ≤ a + 2 * C + 1 := by
              have h1 := nat_size_mono' hsd_le
              have h2 := nat_size_mul_le' a (C ^ 2)
              have h3 := nat_size_pow_le C 2
              have h4 := nat_size_le_self' a
              have h5 := nat_size_le_self' C
              omega
            have h2a_sz : (2 * a).size ≤ 2 * a := nat_size_le_self' (2 * a)
            have hmax : max (4 * (1 + R * (R + 3)) + 4 * (R + 2) + 2) 1 =
                4 * (1 + R * (R + 3)) + 4 * (R + 2) + 2 := Nat.max_eq_left (by omega)
            rw [hmax]
            have hRR : R * (R + 3) + (R + 2) ≤ (R + 2) ^ 2 + 2 * (R + 2) := by clear * -; ring_nf; omega
            have hR2 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
            have h4 : 4 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
            nlinarith only [hsd_sz, h2a_sz, hRR, hR2, h4])
      have hInc : DetSpec (.assign (base + 4) (.add (.var (base + 4)) (.const 1)))
          S3 (fun _ e' => InvIn e' ∧ VIn e' < VIn e0) (fun _ => 2 * (R + 2) + 6) := by
        refine detSpec_weaken (detSpec_assign (base + 4) (.add (.var (base + 4)) (.const 1)) S3)
          (fun _ h => h) ?_ ?_
        · rintro e e' ⟨hA1, hR1, hP1, h2A1, hI1, hO1, hPx1, hJ1, hU1⟩ rfl _
          rw [evalExpr_add_one e (base + 4) hJ1]
          refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base + 4), hA1],
            by simp [envSet_ne _ (by omega : rR ≠ base + 4), hR1],
            by simp [envSet_ne _ (by omega : rPts ≠ base + 4), hP1],
            by simp [h2A1],
            by simp [hI1],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 4), hO1],
            by simp [hPx1],
            j + 1, by omega, by simp,
            by simp [hU1]⟩, ?_⟩
          simp only [VIn, envSet_self, hJ0, natOfVal_valOfNat]; omega
        · rintro e ⟨_, _, _, _, _, _, _, hJ1, _⟩
          rw [evalExpr_add_one e (base + 4) hJ1]
          simp only [bitLen_valOfNat]
          have : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjR)) (nat_size_le_self' R)
          omega
      have h34 := detSpec_seq_chain hIte hInc
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 6 * (R + 2) ^ 2 + 8 * a + 4 * C + 50)
        (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
          have : 2 * (R + 2) ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          omega)
      have h234 := detSpec_seq_chain hSq h34
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 45 * (a + 2) ^ 2 * (C + 2) ^ 2 + 6 * (R + 2) ^ 2 + 8 * a + 4 * C + 55)
        (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
      have h1234 := detSpec_seq_chain hGetPy h234
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 55 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2)
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by
          set U := (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2
          have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR2 : 4 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have hT1 : 4 * (45 * (a + 2) ^ 2 * (C + 2) ^ 2) ≤ 45 * U := by
            have h1 : 4 * ((a + 2) ^ 2 * (C + 2) ^ 2) ≤ U := by
              calc 4 * ((a + 2) ^ 2 * (C + 2) ^ 2) = (a + 2) ^ 2 * 4 * (C + 2) ^ 2 := by ring
                _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR2)
            calc 4 * (45 * (a + 2) ^ 2 * (C + 2) ^ 2) = 45 * (4 * ((a + 2) ^ 2 * (C + 2) ^ 2)) := by ring
              _ ≤ 45 * U := Nat.mul_le_mul_left 45 h1
          have hT2 : 16 * (R + 2) ^ 2 ≤ U := by
            calc 16 * (R + 2) ^ 2 = 4 * (R + 2) ^ 2 * 4 := by ring
              _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul_right _ hA2) hC2
          have hT3 : R * (2 + a * (C + 3)) ≤ U := by
            have h1 : 2 + a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
            have hR1 : R ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
            calc R * (2 + a * (C + 3)) ≤ (R + 2) ^ 2 * ((a + 2) ^ 2 * (C + 2) ^ 2) := Nat.mul_le_mul hR1 h1
              _ = U := by ring
          have hT4 : 16 * (a + 2) ≤ U := by
            have : a + 2 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
            calc 16 * (a + 2) = (a + 2) * 4 * 4 := by ring
              _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul this hR2) hC2
          have hT5 : 16 * (C + 2) ≤ U := by
            have : C + 2 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
            calc 16 * (C + 2) = 4 * 4 * (C + 2) := by ring
              _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA2 hR2) this
          have hT6 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have hT0 : 64 ≤ U := by
            have : 4 * 4 * 4 ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA2 hR2) hC2
            omega
          have h55 : 55 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 = 55 * U := by ring
          omega)
      exact h1234 e0 rfl
    have hInLoop := detSpec_while_uniform (eLt (.var (base + 4)) (.var base)) _ InvIn VIn
      (fun _ => 55 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2)
      (56 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2)
      (5 * R + 17)
      hInBody
      (by
        rintro e ⟨_, _, _, _, hI1, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 4) base hJ1 hI1 hj
        have hsr : r.size ≤ R := le_trans (nat_size_mono' hr) (nat_size_le_self' R)
        have hG : 5 * R + 17 ≤ (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 := by
          have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR2 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have : 16 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 := by
            calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
              _ ≤ (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hA2 hR2) hC2
          omega
        have h55 : 55 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 =
            55 * ((a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2) := by ring
        have h56 : 56 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2 =
            56 * ((a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2) := by ring
        linarith only [hguard, hsr, hG, h55, h56])
      (by
        rintro e ⟨_, _, _, _, hI1, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 4) base hJ1 hI1 hj
        have hsr : r.size ≤ R := le_trans (nat_size_mono' hr) (nat_size_le_self' R)
        omega)
    -- After inner loop, call progMex and push
    let AfterIn : (ℕ → Val) → Prop := fun e =>
      e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
      e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
      e rOut = valOfList valOfNat cols ∧ e (base + 3) = valOfList valOfNat (usedUpTo r)
    let AfterMex : (ℕ → Val) → Prop := fun e =>
      e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
      e (base + 1) = valOfNat (2 * a) ∧ e base = valOfNat r ∧
      e rOut = valOfList valOfNat cols ∧ e (base + 6) = valOfNat (mex (usedUpTo r))
    have hMex : DetSpec (progMex (base + 3) (base + 6) (base + 8))
        AfterIn (fun _ e' => AfterMex e')
        (fun _ => 24 * ((usedUpTo r).length + 2) ^ 3 * (R + 3)) :=
      detSpec_weaken
        (progMex_spec (base + 3) (base + 6) (base + 8) (by omega) (by omega) (by omega)
          (usedUpTo r) R (hused_le_R r le_rfl))
        (fun _ h => h.2.2.2.2.2.2)
        (fun e e' h hM hfr => by
          have hfr' := frame_of_mods_Ico (progMex_mods (base + 3) (base + 6) (base + 8)) hfr
          exact ⟨by rw [hfr' rA (by omega) (by omega), h.1],
            by rw [hfr' rR (by omega) (by omega), h.2.1],
            by rw [hfr' rPts (by omega) (by omega), h.2.2.1],
            by rw [hfr' (base + 1) (by omega) (by omega), h.2.2.2.1],
            by rw [hfr' base (by omega) (by omega), h.2.2.2.2.1],
            by rw [hfr' rOut (by omega) (by omega), h.2.2.2.2.2.1], hM⟩)
        (fun _ _ => le_rfl)
    have hPush : DetSpec
        (seqAssigns [(rOut, .push (.var rOut) (.var (base + 6))),
                     (base, .add (.var base) (.const 1))])
        AfterMex (fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (fun _ => 2 * (1 + R * (R + 3)) + 4 * (R + 2) + 8) := by
      refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
      · rintro e e' ⟨hA1, hR1, hP1, h2A1, hI1, hO1, hM1⟩ rfl _
        have hp := evalExpr_push_var e rOut (base + 6) (by rw [hO1, valOfList_eq_arr]) hM1
        have hstepEq : cols.map valOfNat ++ [valOfNat (mex (usedUpTo r))] =
            (greedyColorLeftList C a (r + 1)).map valOfNat := by
          simp only [greedyColorLeftList, greedyColorLeftStep, cols, hcols_len, usedUpTo,
            List.map_append, List.map_cons, List.map_nil]
        rw [hstepEq, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp
        have ha := evalExpr_add_one (envSet e rOut (valOfList valOfNat (greedyColorLeftList C a (r + 1))))
          base (by rw [envSet_ne _ (by omega : base ≠ rOut), hI1])
        rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hA1],
          by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hR1],
          by simp [envSet_ne _ (by omega : rPts ≠ base), envSet_ne _ hOutPts.symm, hP1],
          by simp [envSet_ne _ (by omega : base + 1 ≠ rOut), h2A1],
          r + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base)]⟩, ?_⟩
        simp only [VOut, envSet_self, hI, natOfVal_valOfNat]; omega
      · rintro e ⟨_, _, _, _, hI1, hO1, hM1⟩
        have hp := evalExpr_push_var e rOut (base + 6) (by rw [hO1, valOfList_eq_arr]) hM1
        rw [← valOfList_eq_arr] at hp
        have ha := evalExpr_add_one (envSet e rOut (.arr (cols.map valOfNat ++ [valOfNat (mex (usedUpTo r))])))
          base (by rw [envSet_ne _ (by omega : base ≠ rOut), hI1])
        rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]
        dsimp only
        have hblC : (valOfList valOfNat cols).bitLen ≤ 1 + R * (R + 3) := hbl_cols r hr
        have hm_le : mex (usedUpTo r) ≤ R := le_trans (mex_le_length _) (le_trans (hused_len r le_rfl) hr)
        have hsm : (mex (usedUpTo r)).size ≤ R := le_trans (nat_size_mono' hm_le) (nat_size_le_self' R)
        have hsr : r.size ≤ R := le_trans (nat_size_mono' hr) (nat_size_le_self' R)
        simp only [bitLen_valOfNat]; omega
    have hTail := detSpec_seq_chain hMex hPush
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 15 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
      (fun _ _ _ _ _ hp _ => hp)
      (fun _ _ _ _ => by
        have hulen : (usedUpTo r).length ≤ R := le_trans (hused_len r le_rfl) hr
        have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
        have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
        have hM1 : ((usedUpTo r).length + 2) ^ 3 * (R + 3) ≤ 2 * (R + 2) ^ 4 := by
          have hL3 : ((usedUpTo r).length + 2) ^ 3 ≤ (R + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have hR3 : R + 3 ≤ 2 * (R + 2) := by omega
          calc ((usedUpTo r).length + 2) ^ 3 * (R + 3)
              ≤ (R + 2) ^ 3 * (2 * (R + 2)) := Nat.mul_le_mul hL3 hR3
            _ = 2 * (R + 2) ^ 4 := by ring
        have hM2 : 24 * ((usedUpTo r).length + 2) ^ 3 * (R + 3) ≤
            10 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by
          have h1 : 24 * ((usedUpTo r).length + 2) ^ 3 * (R + 3) ≤ 48 * (R + 2) ^ 4 := by
            calc 24 * ((usedUpTo r).length + 2) ^ 3 * (R + 3)
                = 24 * (((usedUpTo r).length + 2) ^ 3 * (R + 3)) := by ring
              _ ≤ 24 * (2 * (R + 2) ^ 4) := Nat.mul_le_mul_left 24 hM1
              _ = 48 * (R + 2) ^ 4 := by ring
          have h2 : 16 * (R + 2) ^ 4 ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
            calc 16 * (R + 2) ^ 4 = 4 * (R + 2) ^ 4 * 4 := by ring
              _ ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hA2) hC2
          omega
        have hP2 : 2 * (1 + R * (R + 3)) + 4 * (R + 2) + 9 ≤
            5 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by
          have hR24 : (R + 2) ^ 2 ≤ (R + 2) ^ 4 := by
            have : 1 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
            calc (R + 2) ^ 2 = (R + 2) ^ 2 * 1 := by ring
              _ ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_left _ this
              _ = (R + 2) ^ 4 := by ring
          have hRR : R * (R + 3) ≤ 2 * (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR1 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have h4 : 4 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have h16 : 16 * (R + 2) ^ 4 ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
            calc 16 * (R + 2) ^ 4 = 4 * (R + 2) ^ 4 * 4 := by ring
              _ ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ hA2) hC2
          linarith only [hR24, hRR, hR1, h4, h16]
        have h15 : 15 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
            15 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
        linarith only [hM2, hP2, h15])
    have hMidLoop := detSpec_seq
      (detSpec_weaken hInLoop (fun _ h => h) (by
        rintro _ e _ ⟨⟨hA1, hR1, hP1, h2A1, hI1, hO1, _, j, hj, hJ1, hU1⟩, hcnd⟩ _
        have hnlt : ¬ j < r := by
          rw [(evalExpr_eLt_nat e (base + 4) base hJ1 hI1).1] at hcnd
          exact of_decide_eq_false hcnd
        have hjr : j = r := by omega
        rw [hjr] at hU1
        exact ⟨hA1, hR1, hP1, h2A1, hI1, hO1, hU1⟩) (fun _ _ => le_rfl))
      hTail
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun e => 1 + (VIn e * (56 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2) + (5 * R + 17)) +
        15 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
      (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
    have hFull := detSpec_seq
      (detSpec_seqAssigns [(base + 2, .get (.var rPts) (.var base)),
                           (base + 3, .emptyArr), (base + 4, .const 0)] (fun e => e = env))
      hMidLoop
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 75 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg := evalExpr_get e rPts base (by rw [hLPts, valOfPts_eq_arr]) hI
        rw [valOfPts_getD C a R r hlt, ← valOfPts_eq_arr] at hg
        rw [evalAssigns_cons_eq hg, evalAssigns_cons_eq (evalExpr_emptyArr _),
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 4), envSet_ne _ (by omega : rA ≠ base + 3),
            envSet_ne _ (by omega : rA ≠ base + 2), hLA],
          by simp [envSet_ne _ (by omega : rR ≠ base + 4), envSet_ne _ (by omega : rR ≠ base + 3),
            envSet_ne _ (by omega : rR ≠ base + 2), hLR],
          by simp [envSet_ne _ (by omega : rPts ≠ base + 4), envSet_ne _ (by omega : rPts ≠ base + 3),
            envSet_ne _ (by omega : rPts ≠ base + 2), hLPts],
          by simp [hL2A],
          by simp [hI],
          by simp [envSet_ne _ (by omega : rOut ≠ base + 4), envSet_ne _ (by omega : rOut ≠ base + 3),
            envSet_ne _ (by omega : rOut ≠ base + 2), hO],
          by simp,
          0, Nat.zero_le r, by simp,
          by simp [usedUpTo, valOfList]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg := evalExpr_get e rPts base (by rw [hLPts, valOfPts_eq_arr]) hI
        rw [← valOfPts_eq_arr] at hg
        rw [evalAssigns_cons_eq hg, evalAssigns_cons_eq (evalExpr_emptyArr _),
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        simp only [VIn, envSet_self, natOfVal_valOfNat, Nat.sub_zero, bitLen_valOfNat]
        have hsr : r.size ≤ R := le_trans (nat_size_mono' hr) (nat_size_le_self' R)
        have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
        have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
        have hR24 : r * (R + 2) ^ 2 ≤ (R + 2) ^ 4 := by
          have : r ≤ (R + 2) ^ 2 := by nlinarith only [hr]
          calc r * (R + 2) ^ 2 ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_right _ this
            _ = (R + 2) ^ 4 := by ring
        have hLoopBd : r * (56 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2) ≤
            56 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
          calc r * (56 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2) ^ 2)
              = 56 * (a + 2) ^ 2 * (r * (R + 2) ^ 2) * (C + 2) ^ 2 := by ring
            _ ≤ 56 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR24)
        have hPtsBd : R * (2 + a * (C + 3)) ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
          have h1 : 2 + a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by
            have : a + 2 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
            have : C + 3 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
            have hmul : a * (C + 3) ≤ (a + 2) * (C + 2) ^ 2 := Nat.mul_le_mul (by omega) this
            nlinarith only [hmul, ‹a + 2 ≤ (a + 2) ^ 2›, hC2]
          have hR1 : R ≤ (R + 2) ^ 4 := by
            have h2 : R ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
            have h3 : (R + 2) ^ 2 ≤ (R + 2) ^ 4 := by
              have : 1 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
              calc (R + 2) ^ 2 = (R + 2) ^ 2 * 1 := by ring
                _ ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_left _ this
                _ = (R + 2) ^ 4 := by ring
            omega
          calc R * (2 + a * (C + 3)) ≤ (R + 2) ^ 4 * ((a + 2) ^ 2 * (C + 2) ^ 2) := Nat.mul_le_mul hR1 h1
            _ = (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by ring
        have hR4 : R + 2 ≤ (R + 2) ^ 4 := by
          have h1 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          have h2 : 1 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
          calc R + 2 ≤ (R + 2) ^ 2 := h1
            _ = (R + 2) ^ 2 * 1 := by ring
            _ ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_left _ h2
            _ = (R + 2) ^ 4 := by ring
        have h16R : 16 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
          calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
            _ ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul hA2 hR4) hC2
        have h56 : 56 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
            56 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
        have h15 : 15 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
            15 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
        have h75 : 75 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
            75 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
        linarith only [hbl_pts, hsr, hLoopBd, hPtsBd, h16R, h56, h15, h75])
    exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (eLt (.var base) (.var rR)) _ InvOut VOut
    (fun _ => 75 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
    (76 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
    (5 * R + 17)
    hOutBody
    (by
      rintro env ⟨_, hLR, _, _, r, hr, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hr
      have hsR := nat_size_le_self' R
      have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      have hR4 : R + 2 ≤ (R + 2) ^ 4 := by
        have h1 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
        have h2 : 1 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
        calc R + 2 ≤ (R + 2) ^ 2 := h1
          _ = (R + 2) ^ 2 * 1 := by ring
          _ ≤ (R + 2) ^ 2 * (R + 2) ^ 2 := Nat.mul_le_mul_left _ h2
          _ = (R + 2) ^ 4 := by ring
      have h16 : 16 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 := by
        calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
          _ ≤ (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hA2 hR4) hC2
      have h75 : 75 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
          75 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
      have h76 : 76 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 =
          76 * ((a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by ring
      linarith only [hguard, hsR, h16, h75, h76])
    (by
      rintro env ⟨_, hLR, _, _, r, hr, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hr
      have hsR := nat_size_le_self' R
      omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rOut, .emptyArr), (base, .const 0), (base + 1, .add (.var rA) (.var rA))] _)
    hOutLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLR, hLPts⟩ rfl _
    have hadd := evalExpr_add_nat (envSet (envSet env rOut (.arr [])) base (valOfNat 0)) rA rA
      (by rw [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA])
      (by rw [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA])
    rw [show a + a = 2 * a by ring] at hadd
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env),
      evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq hadd]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 1), envSet_ne _ (by omega : rA ≠ base),
        envSet_ne _ hOutA.symm, hLA],
      by simp [envSet_ne _ (by omega : rR ≠ base + 1), envSet_ne _ (by omega : rR ≠ base),
        envSet_ne _ hOutR.symm, hLR],
      by simp [envSet_ne _ (by omega : rPts ≠ base + 1), envSet_ne _ (by omega : rPts ≠ base),
        envSet_ne _ hOutPts.symm, hLPts],
      by simp, 0, Nat.zero_le R, by simp,
      by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ (by omega : rOut ≠ base),
        greedyColorLeftList, valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, hLR, _, _, r, hr, hI, hO⟩, hcond⟩ _ _
    have hnlt : ¬ r < R := by
      rw [(evalExpr_eLt_nat env₂ base rR hI hLR).1] at hcond
      exact of_decide_eq_false hcond
    have hrR : r = R := by omega
    subst hrR; exact hO
  · rintro env env₁ ⟨hLA, _, _⟩ rfl _
    have hadd := evalExpr_add_nat (envSet (envSet env rOut (.arr [])) base (valOfNat 0)) rA rA
      (by rw [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA])
      (by rw [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA])
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env),
      evalAssigns_cons_eq (evalExpr_const_zero _),
      evalAssigns_singleton_eq hadd]
    simp only [VOut, envSet_ne _ (by omega : base ≠ base + 1), envSet_self, natOfVal_valOfNat,
      Nat.sub_zero, bitLen_valOfNat]
    have hsa := nat_size_le_self' a
    have h1 : R * (76 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) ≤
        76 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 := by
      calc R * (76 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
          ≤ (R + 2) * (76 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 76 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 := by ring
    have hA2 : a + 2 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
    have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
    have hR5 : R + 2 ≤ (R + 2) ^ 5 := by
      have h2 : R + 2 ≤ (R + 2) ^ 2 := by clear * -; ring_nf; omega
      have h3 : 1 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
      calc R + 2 ≤ (R + 2) ^ 2 := h2
        _ = (R + 2) ^ 2 * 1 := by ring
        _ ≤ (R + 2) ^ 2 * (R + 2) ^ 3 := Nat.mul_le_mul_left _ h3
        _ = (R + 2) ^ 5 := by ring
    have hR5_16 : 32 ≤ (R + 2) ^ 5 := by
      have : 2 ^ 5 ≤ (R + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      norm_num at this; exact this
    have hT1 : 16 * (R + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 := by
      have hA4 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
        _ ≤ (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hA4 hR5) hC2
    have hT2 : 16 * (a + 2) ≤ (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 := by
      calc 16 * (a + 2) ≤ (a + 2) * 32 * 4 := by omega
        _ ≤ (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hA2 hR5_16) hC2
    have h76 : 76 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 =
        76 * ((a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2) := by ring
    have h80 : 80 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 =
        80 * ((a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2) := by ring
    linarith only [hsa, h1, hT1, hT2, h76, h80]

end GraphProgs

/-! ## Section 6: Distance edges, class edge grouping, greedy bin colouring, chunking, and `allBlocks` -/

section PackingProgs

/-- Concrete `Val` encoding of a coloured edge `((u, v), c)` as a pair `[valOfEdge e, valOfNat c]`. -/
def valOfColoredEdge {R : ℕ} (p : (Fin R × Fin R) × ℕ) : Val :=
  valOfPair (valOfEdge p.1) (valOfNat p.2)

lemma bitLen_valOfColoredEdge_le {R U : ℕ} {p : (Fin R × Fin R) × ℕ} (hp : p.2 ≤ U) :
    (valOfColoredEdge p).bitLen ≤ 2 * R.size + U.size + 12 := by
  unfold valOfColoredEdge
  have he := bitLen_valOfEdge_le p.1
  have hc := nat_size_mono' hp
  simp only [bitLen_valOfPair, bitLen_valOfNat]
  omega

lemma greedyBinColor_foldl_length {R : ℕ} (B : ℕ) :
    ∀ (es : List (Fin R × Fin R)) (acc : List ((Fin R × Fin R) × ℕ)),
      (es.foldl (greedyBinColorStep B) acc).length = acc.length + es.length
  | [], acc => by simp
  | e :: rest, acc => by
    simp only [List.foldl_cons, greedyBinColor_foldl_length B rest, greedyBinColorStep,
      List.length_append, List.length_cons, List.length_nil]
    omega

lemma greedyBinColor_foldl_col_le {R : ℕ} (B : ℕ) :
    ∀ (es : List (Fin R × Fin R)) (acc : List ((Fin R × Fin R) × ℕ)),
      (∀ p ∈ acc, p.2 ≤ acc.length) →
      ∀ p ∈ es.foldl (greedyBinColorStep B) acc, p.2 ≤ acc.length + es.length
  | [], acc, hacc, p, hp => by simpa using hacc p hp
  | e :: rest, acc, hacc, p, hp => by
    simp only [List.foldl_cons] at hp
    have hstep_len : (greedyBinColorStep B acc e).length = acc.length + 1 := by
      simp [greedyBinColorStep]
    have hstep_le : ∀ q ∈ greedyBinColorStep B acc e, q.2 ≤ (greedyBinColorStep B acc e).length := by
      intro q hq
      simp only [greedyBinColorStep, List.mem_append, List.mem_singleton] at hq
      rw [hstep_len]
      rcases hq with hq | rfl
      · exact le_trans (hacc q hq) (Nat.le_succ _)
      · have hfm : ∀ (l : List ((Fin R × Fin R) × ℕ)) (f : ((Fin R × Fin R) × ℕ) → Option ℕ),
            (l.filterMap f).length ≤ l.length := by
          intro l f; induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.filterMap_cons, List.length_cons]
            cases f x with
            | none => exact le_trans ih (Nat.le_succ _)
            | some _ => simp; omega
        have hmex := mex_le_length
          (acc.filterMap fun p => if binConflict B e p.1 then some p.2 else none)
        have hlen := hfm acc (fun p => if binConflict B e p.1 then some p.2 else none)
        omega
    have hres := greedyBinColor_foldl_col_le B rest (greedyBinColorStep B acc e) hstep_le p hp
    rw [hstep_len] at hres
    simp only [List.length_cons]
    omega

lemma greedyBinColor_length {R : ℕ} (B : ℕ) (es : List (Fin R × Fin R)) :
    (greedyBinColor B es).length = es.length := by
  simpa [greedyBinColor] using greedyBinColor_foldl_length B es []

lemma greedyBinColor_col_le {R : ℕ} (B : ℕ) (es : List (Fin R × Fin R)) :
    ∀ p ∈ greedyBinColor B es, p.2 ≤ es.length := by
  simpa [greedyBinColor] using greedyBinColor_foldl_col_le B es [] (by simp)

/-- Compute `valOfNat (if distEdge C a x y then 1 else 0)` into `rOut`.
Modifies `rOut` and `base .. base + 7`. -/
def progDistEdge (C rA rPx rPy rOut base : ℕ) : DetProg :=
  .seq (progSqDist rA rPx rPy base (base + 3))
    (seqAssigns
      [(base + 1, .mul (.const 6) (.var base)),
       (base + 2, .mul (.var rA) (.const (((C ^ 2 - 1 : ℕ) : ℤ)))),
       (base + 3, .sub (.var (base + 1)) (.var (base + 2))),
       (base + 4, .mul (.const 6) (.var rA)),
       (base + 5, .sub (.const 0) (.var (base + 4))),
       (base + 6, .le (.var (base + 5)) (.var (base + 3))),
       (base + 7, .le (.var (base + 3)) (.var (base + 4))),
       (rOut, .mul (.var (base + 6)) (.var (base + 7)))])

lemma progDistEdge_mods (C rA rPx rPy rOut base : ℕ) :
    (progDistEdge C rA rPx rPy rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 8)) := by
  intro r hr
  simp only [progDistEdge, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with h1 | h2
  · have := progSqDist_mods rA rPx rPy base (base + 3) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this
    omega
  · omega

theorem progDistEdge_spec (C rA rPx rPy rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (hPx : rPx < base) (hPy : rPy < base) (_ : rOut < base)
    {a : ℕ} (x y : Fin a → ℕ) (hx : ∀ i, x i ≤ C) (hy : ∀ i, y i ≤ C) :
    DetSpec (progDistEdge C rA rPx rPy rOut base)
      (fun env => env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y)
      (fun _ env' => env' rOut = valOfNat (if distEdge C a x y then 1 else 0))
      (fun _ => 80 * (a + 2) ^ 2 * (C + 2) ^ 2) := by
  set sd := sqDist x y
  have hsd_le : sd ≤ a * C ^ 2 := by
    have h1 : sd = ∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)).natAbs ^ 2 := rfl
    rw [h1]
    have hle : ∑ i : Fin a, ((x i : ℤ) - (y i : ℤ)).natAbs ^ 2 ≤ ∑ _ : Fin a, C ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hx' := hx i; have hy' := hy i
      have habs : ((x i : ℤ) - (y i : ℤ)).natAbs ≤ C := by omega
      exact Nat.pow_le_pow_left habs 2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hle
  set diff : ℤ := ((6 * sd : ℕ) : ℤ) - ((a * (C ^ 2 - 1) : ℕ) : ℤ)
  have hdiff_eq : diff = 6 * (sd : ℤ) - (a : ℤ) * ((C : ℤ) ^ 2 - 1) := by
    have hC1 : 1 ≤ C ^ 2 := by
      have : 1 * 1 ≤ C * C := Nat.mul_le_mul hC hC
      simpa [sq] using this
    simp only [diff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hC1, Nat.cast_pow, Nat.cast_one]
  have hbool_eq : (if -(6 * a : ℤ) ≤ diff then 1 else 0) * (if diff ≤ (6 * a : ℤ) then 1 else 0) =
      if distEdge C a x y then 1 else 0 := by
    simp only [distEdge]
    split_ifs <;> simp_all <;> omega
  have hSq : DetSpec (progSqDist rA rPx rPy base (base + 3))
      (fun env => env rA = valOfNat a ∧ env rPx = valOfPt x ∧ env rPy = valOfPt y)
      (fun _ env₁ => env₁ rA = valOfNat a ∧ env₁ base = valOfNat sd)
      (fun _ => 45 * (a + 2) ^ 2 * (C + 2) ^ 2) :=
    detSpec_weaken
      (progSqDist_spec rA rPx rPy base (base + 3) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) x y hx hy)
      (fun _ h => h)
      (fun env env₁ h hO hfr => by
        have hfr' := frame_of_mods_Ico (progSqDist_mods rA rPx rPy base (base + 3)) hfr
        exact ⟨by rw [hfr' rA (by omega) (by omega), h.1], hO⟩)
      (fun _ _ => le_rfl)
  set tailList : List (ℕ × Expr) :=
    [(base + 1, .mul (.const 6) (.var base)),
     (base + 2, .mul (.var rA) (.const (((C ^ 2 - 1 : ℕ) : ℤ)))),
     (base + 3, .sub (.var (base + 1)) (.var (base + 2))),
     (base + 4, .mul (.const 6) (.var rA)),
     (base + 5, .sub (.const 0) (.var (base + 4))),
     (base + 6, .le (.var (base + 5)) (.var (base + 3))),
     (base + 7, .le (.var (base + 3)) (.var (base + 4))),
     (rOut, .mul (.var (base + 6)) (.var (base + 7)))]
  have hTailEval : ∀ env₁, env₁ rA = valOfNat a → env₁ base = valOfNat sd →
      (evalAssigns env₁ tailList).1 rOut = valOfNat (if distEdge C a x y then 1 else 0) ∧
      (evalAssigns env₁ tailList).2 ≤ 34 * (a + 2) ^ 2 * (C + 2) ^ 2 := by
    intro env₁ hLA hLSd
    have hm1 := evalExpr_const_mul_nat env₁ 6 base hLSd
    rw [Nat.cast_ofNat] at hm1
    set e1 := envSet env₁ (base + 1) (valOfNat (6 * sd))
    have hm2 := evalExpr_mul_const_nat e1 rA (C ^ 2 - 1)
      (by dsimp only [e1]; rw [envSet_ne _ (by omega : rA ≠ base + 1), hLA])
    set e2 := envSet e1 (base + 2) (valOfNat (a * (C ^ 2 - 1)))
    have hsub := evalExpr_sub_int e2 (base + 1) (base + 2)
      (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 1 ≠ base + 2), envSet_self]; rfl)
      (by dsimp only [e2]; rw [envSet_self]; rfl)
    set e3 := envSet e2 (base + 3) (valOfInt diff)
    have hm3 := evalExpr_const_mul_nat e3 6 rA
      (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : rA ≠ base + 3),
          envSet_ne _ (by omega : rA ≠ base + 2), envSet_ne _ (by omega : rA ≠ base + 1), hLA])
    rw [Nat.cast_ofNat] at hm3
    set e4 := envSet e3 (base + 4) (valOfNat (6 * a))
    have hneg := evalExpr_zero_sub_nat e4 (base + 4) (by dsimp only [e4]; rw [envSet_self])
    set e5 := envSet e4 (base + 5) (valOfInt (-((6 * a : ℕ) : ℤ)))
    have hle1 := evalExpr_le_int_val e5 (base + 5) (base + 3)
      (by dsimp only [e5]; rw [envSet_self])
      (by dsimp only [e5, e4, e3]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 5),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), envSet_self])
    set b1 : ℕ := if -((6 * a : ℕ) : ℤ) ≤ diff then 1 else 0
    set e6 := envSet e5 (base + 6) (valOfNat b1)
    have hle2 := evalExpr_le_int_val e6 (base + 3) (base + 4)
      (by dsimp only [e6, e5, e4, e3]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 6),
          envSet_ne _ (by omega : base + 3 ≠ base + 5),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), envSet_self])
      (by dsimp only [e6, e5, e4]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 6),
          envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self]; rfl)
    set b2 : ℕ := if diff ≤ ((6 * a : ℕ) : ℤ) then 1 else 0
    set e7 := envSet e6 (base + 7) (valOfNat b2)
    have hm4 := evalExpr_mul_nat e7 (base + 6) (base + 7)
      (by dsimp only [e7, e6]; rw [envSet_ne _ (by omega : base + 6 ≠ base + 7), envSet_self])
      (by dsimp only [e7]; rw [envSet_self])
    simp only [tailList]
    rw [evalAssigns_cons_eq hm1, evalAssigns_cons_eq hm2, evalAssigns_cons_eq hsub,
      evalAssigns_cons_eq hm3, evalAssigns_cons_eq hneg, evalAssigns_cons_eq hle1,
      evalAssigns_cons_eq hle2, evalAssigns_singleton_eq hm4]
    refine ⟨?_, ?_⟩
    · simp only [envSet_self]
      have hcast : (-((6 * a : ℕ) : ℤ) = -(6 * a : ℤ)) ∧ (((6 * a : ℕ) : ℤ) = (6 * a : ℤ)) := by
        constructor <;> push_cast <;> ring
      rw [show b1 * b2 = if distEdge C a x y then 1 else 0 by
        simp only [b1, b2, hcast.2]; exact hbool_eq]
    · simp only [bitLen_valOfNat, bitLen_valOfInt, Int.natAbs_natCast]
      have h6 : (6 : ℕ).size = 3 := by decide
      have hsa : a.size ≤ a := nat_size_le_self' a
      have hsC : C.size ≤ C := nat_size_le_self' C
      have hsC2 : (C ^ 2 - 1).size ≤ 2 * C + 1 :=
        le_trans (nat_size_mono' (Nat.sub_le _ _)) (le_trans (nat_size_pow_le C 2) (by omega))
      have hsSd : sd.size ≤ a + 2 * C + 1 := by
        have h1 := nat_size_mono' hsd_le
        have h2 := nat_size_mul_le' a (C ^ 2)
        have h3 := nat_size_pow_le C 2
        omega
      have hs6Sd : (6 * sd).size ≤ a + 2 * C + 4 := by
        have := nat_size_mul_le' 6 sd; omega
      have hsAC2 : (a * (C ^ 2 - 1)).size ≤ a + 2 * C + 1 := by
        have := nat_size_mul_le' a (C ^ 2 - 1); omega
      have hsDiff : diff.natAbs.size ≤ a + 2 * C + 5 := by
        have hle : diff.natAbs ≤ 6 * sd + a * (C ^ 2 - 1) := by
          simp only [diff]; omega
        have h1 := nat_size_mono' hle
        have h2 := nat_size_add_le' (6 * sd) (a * (C ^ 2 - 1))
        omega
      have hs6a : (6 * a).size ≤ a + 3 := by
        have := nat_size_mul_le' 6 a; omega
      have hna : (-((6 * a : ℕ) : ℤ)).natAbs = 6 * a := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      have hsb1 : b1.size ≤ 1 := by simp only [b1]; split_ifs <;> decide
      have hsb2 : b2.size ≤ 1 := by simp only [b2]; split_ifs <;> decide
      rw [hna, h6]
      have hP1 : (sd.size + 2) * 5 ≤ 5 * (a + 2 * C + 3) := by omega
      have hP2 : (a.size + 2) * ((C ^ 2 - 1).size + 2) ≤ (a + 2) * (2 * C + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hP3 : 5 * (a.size + 2) ≤ 5 * (a + 2) := by omega
      have hP4 : (b1.size + 2) * (b2.size + 2) ≤ 9 :=
        le_trans (Nat.mul_le_mul (by omega : b1.size + 2 ≤ 3) (by omega : b2.size + 2 ≤ 3)) (by decide)
      have hAll : 7 + (5 + (a + 2 * C + 3) + 5 * (a + 2 * C + 3)) +
          ((a + 2) + (2 * C + 3) + (a + 2) * (2 * C + 3)) +
          (2 * (a + 2 * C + 6) + 2 * (a + 2 * C + 3)) +
          (5 + (a + 2) + 5 * (a + 2)) +
          (4 + 2 * (a + 5)) +
          (2 * (a + 5) + 2 * (a + 2 * C + 7)) +
          (2 * (a + 2 * C + 7) + 2 * (a + 5)) +
          (3 + 3 + 9) ≤ 34 * (a + 2) ^ 2 * (C + 2) ^ 2 := by
        clear * -; ring_nf; omega
      linarith only [hsa, hsC, hsC2, hsSd, hs6Sd, hsAC2, hsDiff, hs6a, hsb1, hsb2,
        hP1, hP2, hP3, hP4, hAll]
  refine detSpec_seq hSq (detSpec_seqAssigns tailList _)
    (fun _ _ _ hm _ => hm)
    (fun _ env₁ _ _ ⟨hLA, hLSd⟩ hp₂ _ _ => by subst hp₂; exact (hTailEval env₁ hLA hLSd).1)
    (fun _ env₁ _ ⟨hLA, hLSd⟩ _ => by
      have h2 := (hTailEval env₁ hLA hLSd).2
      have hU : 1 ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
      have h45 : 45 * (a + 2) ^ 2 * (C + 2) ^ 2 = 45 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
      have h34 : 34 * (a + 2) ^ 2 * (C + 2) ^ 2 = 34 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
      have h80 : 80 * (a + 2) ^ 2 * (C + 2) ^ 2 = 80 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
      omega)

/-- Enumerate `classEdges C a R (greedyColorLeft C a R) cls` into `rOut`.
Modifies `rOut` and `base .. base + 15`. -/
def progClassEdges (C rA rR rPts rCols rPow24A rCls rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (base, .const 0)])
    (.while (eLt (.var base) (.var rR))
      (.seq (seqAssigns
          [(base + 1, .get (.var rPts) (.var base)),
           (base + 2, .get (.var rCols) (.var base)),
           (base + 3, .const 0)])
        (.seq (.while (eLt (.var (base + 3)) (.var rR))
            (.seq (.assign (base + 4) (.get (.var rPts) (.var (base + 3))))
              (.seq (progDistEdge C rA (base + 1) (base + 4) (base + 5) (base + 8))
                (.seq (.ite (.var (base + 5))
                    (.seq (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
                      (.seq (seqAssigns
                          [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                           (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
                        (.ite (.eq (.var (base + 6)) (.var rCls))
                          (seqAssigns
                            [(base + 7, .emptyArr),
                             (base + 7, .push (.var (base + 7)) (.var base)),
                             (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                             (rOut, .push (.var rOut) (.var (base + 7)))])
                          .skip)))
                    .skip)
                  (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
          (.assign base (.add (.var base) (.const 1))))))

lemma progClassEdges_mods (C rA rR rPts rCols rPow24A rCls rOut base : ℕ) :
    (progClassEdges C rA rR rPts rCols rPow24A rCls rOut base).mods ⊆
      insert rOut (Finset.Ico base (base + 16)) := by
  intro r hr
  simp only [progClassEdges, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty, or_false, or_assoc] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | hDE | hSK | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := progDistEdge_mods C rA (base + 1) (base + 4) (base + 5) (base + 8) hDE
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · have := progSumKey_mods C rA (base + 1) (base + 4) (base + 6) (base + 8) hSK
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem progClassEdges_spec (C rA rR rPts rCols rPow24A rCls rOut base : ℕ) (hC : 0 < C)
    (hA : rA < base) (hR : rR < base) (hPts : rPts < base) (hCols : rCols < base)
    (hPow : rPow24A < base) (hCls : rCls < base) (hOut : rOut < base)
    (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR) (hOutPts : rOut ≠ rPts) (hOutCols : rOut ≠ rCols)
    (hOutPow : rOut ≠ rPow24A) (hOutCls : rOut ≠ rCls)
    (a R cls : ℕ) (hClsBd : cls ≤ (2 * C) ^ a * 24 ^ a) :
    DetSpec (progClassEdges C rA rR rPts rCols rPow24A rCls rOut base)
      (fun env =>
        env rA = valOfNat a ∧ env rR = valOfNat R ∧ env rPts = valOfPts C a R ∧
        env rCols = valOfList valOfNat (greedyColorLeftList C a R) ∧
        env rPow24A = valOfNat (24 ^ a) ∧ env rCls = valOfNat cls)
      (fun _ env' =>
        env' rOut = valOfList valOfEdge (classEdges C a R (greedyColorLeft C a R) cls))
      (fun _ => 280 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2) := by
  let col := greedyColorLeft C a R
  let colsFull := greedyColorLeftList C a R
  have hcols_len : colsFull.length = R := greedyColorLeftList_length C a R
  have hbl_pts : (valOfPts C a R).bitLen ≤ 1 + R * (2 + a * (C + 3)) := by
    have h1 := bitLen_valOfPts_le (a := a) (R := R) hC
    have h2 : a * (C.size + 3) ≤ a * (C + 3) :=
      Nat.mul_le_mul_left a (by have := nat_size_le_self' C; omega)
    have h3 : R * (2 + a * (C.size + 3)) ≤ R * (2 + a * (C + 3)) :=
      Nat.mul_le_mul_left R (by omega)
    omega
  have hbl_cols : (valOfList valOfNat colsFull).bitLen ≤ 1 + R * (R + 3) := by
    have h1 := bitLen_list_nat_le colsFull R (fun u hu => le_of_lt (greedyColorLeftList_lt_len C a R u hu))
    rw [hcols_len] at h1
    have h2 : R * (R.size + 3) ≤ R * (R + 3) :=
      Nat.mul_le_mul_left R (by have := nat_size_le_self' R; omega)
    omega
  have hs24a : (24 ^ a).size ≤ 5 * a + 1 := by
    have h1 := nat_size_pow_le 24 a
    have h24 : (24 : ℕ).size = 5 := by decide
    rw [h24] at h1; omega
  have hs2Ca : ((2 * C) ^ a).size ≤ 2 * a * C + 1 := by
    have h1 := nat_size_pow_le (2 * C) a
    have h2 : a * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul_left a (nat_size_le_self' (2 * C))
    have h3 : a * (2 * C) = 2 * a * C := by ring
    omega
  have hsCls : cls.size ≤ 2 * a * C + 5 * a + 2 := by
    have h1 := nat_size_mono' hClsBd
    have h2 := nat_size_mul_le' ((2 * C) ^ a) (24 ^ a)
    omega
  let rowEdges : Fin R → ℕ → List (Fin R × Fin R) := fun x j =>
    (((List.finRange R).take j).filter fun y =>
      distEdge C a (ptOf C a x.1) (ptOf C a y.1) &&
      decide (sumKey C a (ptOf C a x.1) (ptOf C a y.1) * 24 ^ a + col x = cls)).map fun y => (x, y)
  let outEdges : ℕ → List (Fin R × Fin R) := fun i =>
    ((List.finRange R).take i).flatMap fun x => rowEdges x R
  have hrow_len : ∀ (x : Fin R) (j : ℕ), (rowEdges x j).length ≤ j := fun x j => by
    simp only [rowEdges, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hout_len : ∀ i ≤ R, (outEdges i).length ≤ i * R := by
    intro i _
    have hgen : ∀ (xs : List (Fin R)), (xs.flatMap fun x => rowEdges x R).length ≤ xs.length * R := by
      intro xs; induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hrow_len x R
        have : (rest.length + 1) * R = rest.length * R + R := by ring
        omega
    exact le_trans (hgen _) (Nat.mul_le_mul_right R (by simp))
  have hbl_edges : ∀ (es : List (Fin R × Fin R)), es.length ≤ R * R →
      (valOfList valOfEdge es).bitLen ≤ 1 + R * R * (2 * R + 8) := by
    intro es hlen
    have h1 := bitLen_valOfList_le (enc := valOfEdge) (xs := es) (B := 2 * R + 7)
      (fun e _ => le_trans (bitLen_valOfEdge_le e) (by have := nat_size_le_self' R; omega))
    have h2 : es.length * (1 + (2 * R + 7)) ≤ R * R * (2 * R + 8) :=
      Nat.mul_le_mul hlen (by omega)
    omega
  have hout_full : outEdges R = classEdges C a R col cls := by
    simp only [outEdges, rowEdges, classEdges, List.take_of_length_le (by simp : (List.finRange R).length ≤ R)]
  have hout_succ : ∀ (i : ℕ) (hi : i < R),
      outEdges (i + 1) = outEdges i ++ rowEdges ⟨i, hi⟩ R := by
    intro i hi
    have hi' : i < (List.finRange R).length := by simp [hi]
    simp only [outEdges, List.take_succ_eq_append_getElem hi', List.getElem_finRange,
      Fin.cast_mk, List.flatMap_append, List.flatMap_singleton]
  have hrow_succ : ∀ (x : Fin R) (j : ℕ) (hj : j < R),
      rowEdges x (j + 1) =
        if distEdge C a (ptOf C a x.1) (ptOf C a j) &&
           decide (sumKey C a (ptOf C a x.1) (ptOf C a j) * 24 ^ a + col x = cls)
        then rowEdges x j ++ [(x, ⟨j, hj⟩)] else rowEdges x j := by
    intro x j hj
    have hj' : j < (List.finRange R).length := by simp [hj]
    simp only [rowEdges, List.take_succ_eq_append_getElem hj', List.getElem_finRange,
      Fin.cast_mk, List.filter_append, List.filter_cons, List.filter_nil, List.map_append]
    split_ifs with h <;> simp_all
  set InvOut : (ℕ → Val) → Prop := fun env =>
    env rA = valOfNat a ∧ env rR = valOfNat R ∧ env rPts = valOfPts C a R ∧
    env rCols = valOfList valOfNat colsFull ∧ env rPow24A = valOfNat (24 ^ a) ∧
    env rCls = valOfNat cls ∧
    ∃ i ≤ R, env base = valOfNat i ∧ env rOut = valOfList valOfEdge (outEdges i)
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => R - i
    | none => 0
  have hOutBody : DetSpec
      (.seq (seqAssigns
          [(base + 1, .get (.var rPts) (.var base)),
           (base + 2, .get (.var rCols) (.var base)),
           (base + 3, .const 0)])
        (.seq (.while (eLt (.var (base + 3)) (.var rR))
            (.seq (.assign (base + 4) (.get (.var rPts) (.var (base + 3))))
              (.seq (progDistEdge C rA (base + 1) (base + 4) (base + 5) (base + 8))
                (.seq (.ite (.var (base + 5))
                    (.seq (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
                      (.seq (seqAssigns
                          [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                           (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
                        (.ite (.eq (.var (base + 6)) (.var rCls))
                          (seqAssigns
                            [(base + 7, .emptyArr),
                             (base + 7, .push (.var (base + 7)) (.var base)),
                             (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                             (rOut, .push (.var rOut) (.var (base + 7)))])
                          .skip)))
                    .skip)
                  (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
          (.assign base (.add (.var base) (.const 1)))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var base) (.var rR))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 270 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := by
    intro env ⟨⟨hLA, hLR, hLPts, hLCols, hLPow, hLCls, i, hi, hI, hO⟩, hcond⟩
    have hilt : i < R := by
      rw [(evalExpr_eLt_nat env base rR hI hLR).1] at hcond
      exact of_decide_eq_true hcond
    set xF : Fin R := ⟨i, hilt⟩
    have hiL : i < (greedyColorLeftList C a R).length := by
      rw [greedyColorLeftList_length]; exact hilt
    have hcx_eq : colsFull[i]'hiL = col xF := by
      simp only [col, greedyColorLeft, colsFull, xF,
        List.getElem?_eq_getElem hiL, Option.getD_some]
    have hcx_lt : col xF < R := by
      rw [← hcx_eq]; exact greedyColorLeftList_lt_len C a R _ (List.getElem_mem _)
    set InvIn : (ℕ → Val) → Prop := fun e =>
      e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
      e rCols = valOfList valOfNat colsFull ∧ e rPow24A = valOfNat (24 ^ a) ∧
      e rCls = valOfNat cls ∧ e base = valOfNat i ∧
      e (base + 1) = valOfPt (ptOf C a i) ∧ e (base + 2) = valOfNat (col xF) ∧
      ∃ j ≤ R, e (base + 3) = valOfNat j ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF j)
    set VIn : (ℕ → Val) → ℕ := fun e =>
      match natOfVal (e (base + 3)) with
      | some j => R - j
      | none => 0
    have hInBody : DetSpec
        (.seq (.assign (base + 4) (.get (.var rPts) (.var (base + 3))))
          (.seq (progDistEdge C rA (base + 1) (base + 4) (base + 5) (base + 8))
            (.seq (.ite (.var (base + 5))
                (.seq (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
                  (.seq (seqAssigns
                      [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                       (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
                    (.ite (.eq (.var (base + 6)) (.var rCls))
                      (seqAssigns
                        [(base + 7, .emptyArr),
                         (base + 7, .push (.var (base + 7)) (.var base)),
                         (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                         (rOut, .push (.var rOut) (.var (base + 7)))])
                      .skip)))
                .skip)
              (.assign (base + 3) (.add (.var (base + 3)) (.const 1))))))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 3)) (.var rR))).1.toBool = true)
        (fun e e' => InvIn e' ∧ VIn e' < VIn e)
        (fun _ => 250 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by
      intro e0 ⟨⟨hA0, hR0, hP0, hC0, hPow0, hCls0, hI0, hPx0, hCx0, j, hj, hJ0, hO0⟩, hcnd0⟩
      have hjlt : j < R := by
        rw [(evalExpr_eLt_nat e0 (base + 3) rR hJ0 hR0).1] at hcnd0
        exact of_decide_eq_true hcnd0
      set isE := distEdge C a (ptOf C a i) (ptOf C a j)
      set sk := sumKey C a (ptOf C a i) (ptOf C a j)
      set code := sk * 24 ^ a + col xF
      have hacc_len : (outEdges i ++ rowEdges xF j).length ≤ R * R := by
        rw [List.length_append]
        have h1 := hout_len i hi
        have h2 := hrow_len xF j
        have h3 : (i + 1) * R ≤ R * R := Nat.mul_le_mul_right R hilt
        have h4 : (i + 1) * R = i * R + R := by ring
        omega
      have hbl_acc := hbl_edges (outEdges i ++ rowEdges xF j) hacc_len
      have hsk_lt : sk < (2 * C) ^ a := sumKey_lt hC (ptOf_lt hC a i) (ptOf_lt hC a j)
      have hsSk : sk.size ≤ 2 * a * C + 1 := le_trans (nat_size_mono' (le_of_lt hsk_lt)) hs2Ca
      have hsCode : code.size ≤ 2 * a * C + 5 * a + R + 4 := by
        have h1 := nat_size_add_le' (sk * 24 ^ a) (col xF)
        have h2 := nat_size_mul_le' sk (24 ^ a)
        have h3 : (col xF).size ≤ R := le_trans (nat_size_mono' (le_of_lt hcx_lt)) (nat_size_le_self' R)
        change (sk * 24 ^ a + col xF).size ≤ 2 * a * C + 5 * a + R + 4
        omega
      let Keep : (ℕ → Val) → Prop := fun e =>
        e rA = valOfNat a ∧ e rR = valOfNat R ∧ e rPts = valOfPts C a R ∧
        e rCols = valOfList valOfNat colsFull ∧ e rPow24A = valOfNat (24 ^ a) ∧
        e rCls = valOfNat cls ∧ e base = valOfNat i ∧
        e (base + 1) = valOfPt (ptOf C a i) ∧ e (base + 2) = valOfNat (col xF) ∧
        e (base + 3) = valOfNat j
      let S1 : (ℕ → Val) → Prop := fun e =>
        Keep e ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF j) ∧
        e (base + 4) = valOfPt (ptOf C a j)
      let S2 : (ℕ → Val) → Prop := fun e =>
        Keep e ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF j) ∧
        e (base + 4) = valOfPt (ptOf C a j) ∧ e (base + 5) = valOfNat (if isE then 1 else 0)
      let S3 : (ℕ → Val) → Prop := fun e =>
        Keep e ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF (j + 1))
      -- Step 1: get py
      have hGetPy : DetSpec (.assign (base + 4) (.get (.var rPts) (.var (base + 3))))
          (fun e => e = e0) (fun _ e₁ => S1 e₁)
          (fun _ => 2 * (1 + R * (2 + a * (C + 3))) + 2 * (R + 2)) := by
        refine detSpec_weaken (detSpec_assign (base + 4) (.get (.var rPts) (.var (base + 3))) _)
          (fun _ _ => trivial) ?_ ?_
        · rintro e e₁ hEq rfl _
          subst hEq
          have hg := evalExpr_get e rPts (base + 3) (by rw [hP0, valOfPts_eq_arr]) hJ0
          rw [valOfPts_getD C a R j hjlt, ← valOfPts_eq_arr] at hg
          rw [hg]
          exact ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base + 4), hA0],
            by simp [envSet_ne _ (by omega : rR ≠ base + 4), hR0],
            by simp [envSet_ne _ (by omega : rPts ≠ base + 4), hP0],
            by simp [envSet_ne _ (by omega : rCols ≠ base + 4), hC0],
            by simp [envSet_ne _ (by omega : rPow24A ≠ base + 4), hPow0],
            by simp [envSet_ne _ (by omega : rCls ≠ base + 4), hCls0],
            by simp [hI0],
            by simp [hPx0],
            by simp [hCx0],
            by simp [hJ0]⟩,
            by simp [envSet_ne _ (by omega : rOut ≠ base + 4), hO0], by simp⟩
        · rintro e hEq; subst hEq
          have hg := evalExpr_get e rPts (base + 3) (by rw [hP0, valOfPts_eq_arr]) hJ0
          rw [← valOfPts_eq_arr] at hg; rw [hg]; dsimp only; simp only [bitLen_valOfNat]
          have : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjlt)) (nat_size_le_self' R)
          omega
      -- Step 2: progDistEdge
      have hDE : DetSpec (progDistEdge C rA (base + 1) (base + 4) (base + 5) (base + 8))
          S1 (fun _ e₂ => S2 e₂) (fun _ => 80 * (a + 2) ^ 2 * (C + 2) ^ 2) :=
        detSpec_weaken
          (progDistEdge_spec C rA (base + 1) (base + 4) (base + 5) (base + 8) hC
            (by omega) (by omega) (by omega) (by omega)
            (ptOf C a i) (ptOf C a j)
            (fun t => le_of_lt (ptOf_lt hC a i t)) (fun t => le_of_lt (ptOf_lt hC a j t)))
          (fun _ h => ⟨h.1.1, h.1.2.2.2.2.2.2.2.1, h.2.2⟩)
          (fun e e₂ h hO hfr => by
            have hfr' := frame_of_mods_Ico
              (progDistEdge_mods C rA (base + 1) (base + 4) (base + 5) (base + 8)) hfr
            exact ⟨⟨by rw [hfr' rA (by omega) (by omega), h.1.1],
              by rw [hfr' rR (by omega) (by omega), h.1.2.1],
              by rw [hfr' rPts (by omega) (by omega), h.1.2.2.1],
              by rw [hfr' rCols (by omega) (by omega), h.1.2.2.2.1],
              by rw [hfr' rPow24A (by omega) (by omega), h.1.2.2.2.2.1],
              by rw [hfr' rCls (by omega) (by omega), h.1.2.2.2.2.2.1],
              by rw [hfr' base (by omega) (by omega), h.1.2.2.2.2.2.2.1],
              by rw [hfr' (base + 1) (by omega) (by omega), h.1.2.2.2.2.2.2.2.1],
              by rw [hfr' (base + 2) (by omega) (by omega), h.1.2.2.2.2.2.2.2.2.1],
              by rw [hfr' (base + 3) (by omega) (by omega), h.1.2.2.2.2.2.2.2.2.2]⟩,
              by rw [hfr' rOut (by omega) (by omega), h.2.1],
              by rw [hfr' (base + 4) (by omega) (by omega), h.2.2], hO⟩)
          (fun _ _ => le_rfl)
      -- Step 3: ite isE
      have hIteOuter : DetSpec
          (.ite (.var (base + 5))
            (.seq (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
              (.seq (seqAssigns
                  [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                   (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
                (.ite (.eq (.var (base + 6)) (.var rCls))
                  (seqAssigns
                    [(base + 7, .emptyArr),
                     (base + 7, .push (.var (base + 7)) (.var base)),
                     (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                     (rOut, .push (.var rOut) (.var (base + 7)))])
                  .skip)))
            .skip)
          S2 (fun _ e₃ => S3 e₃)
          (fun _ => 140 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by
        let T1 : (ℕ → Val) → Prop := fun e =>
          Keep e ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF j) ∧
          e (base + 6) = valOfNat sk
        let T2 : (ℕ → Val) → Prop := fun e =>
          Keep e ∧ e rOut = valOfList valOfEdge (outEdges i ++ rowEdges xF j) ∧
          e (base + 6) = valOfNat code
        have hTrue : DetSpec
            (.seq (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
              (.seq (seqAssigns
                  [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                   (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
                (.ite (.eq (.var (base + 6)) (.var rCls))
                  (seqAssigns
                    [(base + 7, .emptyArr),
                     (base + 7, .push (.var (base + 7)) (.var base)),
                     (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                     (rOut, .push (.var rOut) (.var (base + 7)))])
                  .skip)))
            (fun e => S2 e ∧ (evalExpr e (.var (base + 5))).1.toBool = true)
            (fun _ e₃ => S3 e₃)
            (fun _ => 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by
          intro e ⟨hS2, hcndE⟩
          have hisE : isE = true := by
            rw [evalExpr_var, hS2.2.2.2] at hcndE
            cases h : isE
            · simp [h, valOfNat] at hcndE
            · rfl
          have hSK : DetSpec (progSumKey C rA (base + 1) (base + 4) (base + 6) (base + 8))
              (fun u => u = e) (fun _ u₁ => T1 u₁) (fun _ => 70 * (a + 2) ^ 2 * (C + 2) ^ 2) :=
            detSpec_weaken
              (progSumKey_spec C rA (base + 1) (base + 4) (base + 6) (base + 8) hC
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (ptOf C a i) (ptOf C a j) (ptOf_lt hC a i) (ptOf_lt hC a j))
              (fun _ hEq => by subst hEq; exact ⟨hS2.1.1, hS2.1.2.2.2.2.2.2.2.1, hS2.2.2.1⟩)
              (fun u u₁ hEq hO hfr => by
                subst hEq
                have hfr' := frame_of_mods_Ico
                  (progSumKey_mods C rA (base + 1) (base + 4) (base + 6) (base + 8)) hfr
                exact ⟨⟨by rw [hfr' rA (by omega) (by omega), hS2.1.1],
                  by rw [hfr' rR (by omega) (by omega), hS2.1.2.1],
                  by rw [hfr' rPts (by omega) (by omega), hS2.1.2.2.1],
                  by rw [hfr' rCols (by omega) (by omega), hS2.1.2.2.2.1],
                  by rw [hfr' rPow24A (by omega) (by omega), hS2.1.2.2.2.2.1],
                  by rw [hfr' rCls (by omega) (by omega), hS2.1.2.2.2.2.2.1],
                  by rw [hfr' base (by omega) (by omega), hS2.1.2.2.2.2.2.2.1],
                  by rw [hfr' (base + 1) (by omega) (by omega), hS2.1.2.2.2.2.2.2.2.1],
                  by rw [hfr' (base + 2) (by omega) (by omega), hS2.1.2.2.2.2.2.2.2.2.1],
                  by rw [hfr' (base + 3) (by omega) (by omega), hS2.1.2.2.2.2.2.2.2.2.2]⟩,
                  by rw [hfr' rOut (by omega) (by omega), hS2.2.1], hO⟩)
              (fun _ _ => le_rfl)
          have hCode : DetSpec
              (seqAssigns [(base + 7, .mul (.var (base + 6)) (.var rPow24A)),
                           (base + 6, .add (.var (base + 7)) (.var (base + 2)))])
              T1 (fun _ u₂ => T2 u₂)
              (fun _ => 20 * (a + 2) ^ 2 * (R + 2) * (C + 2)) := by
            refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
            · rintro u u₂ ⟨hK, hO1, hSk1⟩ rfl _
              have hm := evalExpr_mul_nat u (base + 6) rPow24A hSk1 hK.2.2.2.2.1
              have ha := evalExpr_add_nat (envSet u (base + 7) (valOfNat (sk * 24 ^ a))) (base + 7) (base + 2)
                (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 7), hK.2.2.2.2.2.2.2.2.1])
              rw [evalAssigns_cons_eq hm, evalAssigns_singleton_eq ha]
              exact ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base + 6), envSet_ne _ (by omega : rA ≠ base + 7), hK.1],
                by simp [envSet_ne _ (by omega : rR ≠ base + 6), envSet_ne _ (by omega : rR ≠ base + 7), hK.2.1],
                by simp [envSet_ne _ (by omega : rPts ≠ base + 6), envSet_ne _ (by omega : rPts ≠ base + 7), hK.2.2.1],
                by simp [envSet_ne _ (by omega : rCols ≠ base + 6), envSet_ne _ (by omega : rCols ≠ base + 7), hK.2.2.2.1],
                by simp [envSet_ne _ (by omega : rPow24A ≠ base + 6), envSet_ne _ (by omega : rPow24A ≠ base + 7), hK.2.2.2.2.1],
                by simp [envSet_ne _ (by omega : rCls ≠ base + 6), envSet_ne _ (by omega : rCls ≠ base + 7), hK.2.2.2.2.2.1],
                by simp [hK.2.2.2.2.2.2.1],
                by simp [hK.2.2.2.2.2.2.2.1],
                by simp [hK.2.2.2.2.2.2.2.2.1],
                by simp [hK.2.2.2.2.2.2.2.2.2]⟩,
                by simp [envSet_ne _ (by omega : rOut ≠ base + 6), envSet_ne _ (by omega : rOut ≠ base + 7), hO1],
                by simp [code]⟩
            · rintro u ⟨hK, _, hSk1⟩
              have hm := evalExpr_mul_nat u (base + 6) rPow24A hSk1 hK.2.2.2.2.1
              have ha := evalExpr_add_nat (envSet u (base + 7) (valOfNat (sk * 24 ^ a))) (base + 7) (base + 2)
                (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 7), hK.2.2.2.2.2.2.2.2.1])
              rw [evalAssigns_cons_eq hm, evalAssigns_singleton_eq ha]; dsimp only
              simp only [bitLen_valOfNat]
              have hsProd : (sk * 24 ^ a).size ≤ 2 * a * C + 5 * a + 2 := by
                have := nat_size_mul_le' sk (24 ^ a); omega
              have hsCx : (col xF).size ≤ R := le_trans (nat_size_mono' (le_of_lt hcx_lt)) (nat_size_le_self' R)
              have hMul : (sk.size + 2) * ((24 ^ a).size + 2) ≤ (2 * a * C + 3) * (5 * a + 3) :=
                Nat.mul_le_mul (by omega) (by omega)
              have hAll : 1 + ((2 * a * C + 3) + (5 * a + 3) + (2 * a * C + 3) * (5 * a + 3)) +
                  (2 * (2 * a * C + 5 * a + 4) + 2 * (R + 2)) ≤
                  20 * (a + 2) ^ 2 * (R + 2) * (C + 2) := by
                clear * -; ring_nf; omega
              linarith only [hsSk, hs24a, hsProd, hsCx, hMul, hAll]
          have hIteIn : DetSpec
              (.ite (.eq (.var (base + 6)) (.var rCls))
                (seqAssigns
                  [(base + 7, .emptyArr),
                   (base + 7, .push (.var (base + 7)) (.var base)),
                   (base + 7, .push (.var (base + 7)) (.var (base + 3))),
                   (rOut, .push (.var rOut) (.var (base + 7)))])
                .skip)
              T2 (fun _ u₃ => S3 u₃)
              (fun _ => 20 * (a + 2) * (R + 2) ^ 3 * (C + 2)) := by
            refine detSpec_ite_const
              (Bt := 2 * (1 + R * R * (2 * R + 8)) + 20 * (R + 2) + 40) (Bf := 1)
              (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
                rintro u u₃ ⟨⟨hK, hO1, hCd1⟩, hcndC⟩ rfl _
                have hceq : code = cls := by
                  rw [evalExpr_eq_nat_val u (base + 6) rCls hCd1 hK.2.2.2.2.2.1] at hcndC
                  by_contra hne; simp [hne, valOfNat] at hcndC
                have hp1 := evalExpr_push_var (envSet u (base + 7) (.arr [])) (base + 7) base
                  (v := valOfNat i) (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base ≠ base + 7), hK.2.2.2.2.2.2.1])
                rw [List.nil_append] at hp1
                have hp2 := evalExpr_push_var (envSet (envSet u (base + 7) (.arr [])) (base + 7) (.arr [valOfNat i]))
                  (base + 7) (base + 3) (v := valOfNat j) (by rw [envSet_self])
                  (by rw [envSet_ne _ (by omega : base + 3 ≠ base + 7), envSet_ne _ (by omega : base + 3 ≠ base + 7),
                      hK.2.2.2.2.2.2.2.2.2])
                rw [List.cons_append, List.nil_append] at hp2
                have hp3 := evalExpr_push_var
                  (envSet (envSet (envSet u (base + 7) (.arr [])) (base + 7) (.arr [valOfNat i]))
                    (base + 7) (.arr [valOfNat i, valOfNat j]))
                  rOut (base + 7) (v := valOfEdge (xF, ⟨j, hjlt⟩))
                  (by rw [envSet_ne _ (by omega : rOut ≠ base + 7), envSet_ne _ (by omega : rOut ≠ base + 7),
                      envSet_ne _ (by omega : rOut ≠ base + 7), hO1, valOfList_eq_arr])
                  (by simp [valOfEdge, valOfPair, xF])
                rw [evalAssigns_cons_eq (evalExpr_emptyArr u), evalAssigns_cons_eq hp1,
                  evalAssigns_cons_eq hp2, evalAssigns_singleton_eq hp3]
                refine ⟨⟨by simp [envSet_ne _ hOutA.symm, envSet_ne _ (by omega : rA ≠ base + 7), hK.1],
                  by simp [envSet_ne _ hOutR.symm, envSet_ne _ (by omega : rR ≠ base + 7), hK.2.1],
                  by simp [envSet_ne _ hOutPts.symm, envSet_ne _ (by omega : rPts ≠ base + 7), hK.2.2.1],
                  by simp [envSet_ne _ hOutCols.symm, envSet_ne _ (by omega : rCols ≠ base + 7), hK.2.2.2.1],
                  by simp [envSet_ne _ hOutPow.symm, envSet_ne _ (by omega : rPow24A ≠ base + 7), hK.2.2.2.2.1],
                  by simp [envSet_ne _ hOutCls.symm, envSet_ne _ (by omega : rCls ≠ base + 7), hK.2.2.2.2.2.1],
                  by simp [envSet_ne _ (by omega : base ≠ rOut), hK.2.2.2.2.2.2.1],
                  by simp [envSet_ne _ (by omega : base + 1 ≠ rOut), hK.2.2.2.2.2.2.2.1],
                  by simp [envSet_ne _ (by omega : base + 2 ≠ rOut), hK.2.2.2.2.2.2.2.2.1],
                  by simp [envSet_ne _ (by omega : base + 3 ≠ rOut), hK.2.2.2.2.2.2.2.2.2]⟩, ?_⟩
                simp only [envSet_self]
                rw [hrow_succ xF j hjlt, if_pos (by simp [isE, code, sk, xF, hisE, hceq]),
                  ← List.append_assoc]; simp [valOfList] )
                (by
                  rintro u ⟨⟨hK, hO1, _⟩, _⟩
                  have hp1 := evalExpr_push_var (envSet u (base + 7) (.arr [])) (base + 7) base
                    (v := valOfNat i) (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base ≠ base + 7), hK.2.2.2.2.2.2.1])
                  rw [List.nil_append] at hp1
                  have hp2 := evalExpr_push_var (envSet (envSet u (base + 7) (.arr [])) (base + 7) (.arr [valOfNat i]))
                    (base + 7) (base + 3) (v := valOfNat j) (by rw [envSet_self])
                    (by rw [envSet_ne _ (by omega : base + 3 ≠ base + 7), envSet_ne _ (by omega : base + 3 ≠ base + 7),
                        hK.2.2.2.2.2.2.2.2.2])
                  rw [List.cons_append, List.nil_append] at hp2
                  have hp3 := evalExpr_push_var
                    (envSet (envSet (envSet u (base + 7) (.arr [])) (base + 7) (.arr [valOfNat i]))
                      (base + 7) (.arr [valOfNat i, valOfNat j]))
                    rOut (base + 7) (v := valOfEdge (xF, ⟨j, hjlt⟩))
                    (by rw [envSet_ne _ (by omega : rOut ≠ base + 7), envSet_ne _ (by omega : rOut ≠ base + 7),
                        envSet_ne _ (by omega : rOut ≠ base + 7), hO1, valOfList_eq_arr])
                    (by simp [valOfEdge, valOfPair, xF])
                  rw [← valOfList_eq_arr] at hp3
                  rw [evalAssigns_cons_eq (evalExpr_emptyArr u), evalAssigns_cons_eq hp1,
                    evalAssigns_cons_eq hp2, evalAssigns_singleton_eq hp3]; dsimp only
                  have hblE := bitLen_valOfEdge_le (xF, ⟨j, hjlt⟩)
                  have hsi : i.size ≤ R := le_trans (nat_size_mono' (le_of_lt hilt)) (nat_size_le_self' R)
                  have hsj : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjlt)) (nat_size_le_self' R)
                  have hsR := nat_size_le_self' R
                  simp only [Val.bitLen_arr, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
                    bitLen_valOfNat]
                  omega))
              (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
                rintro u u₃ ⟨⟨hK, hO1, hCd1⟩, hcndC⟩ hEq _
                subst u₃
                have hcne : code ≠ cls := by
                  rw [evalExpr_eq_nat_val u (base + 6) rCls hCd1 hK.2.2.2.2.2.1] at hcndC
                  intro heq; simp [heq, valOfNat] at hcndC
                exact ⟨hK, by rw [hrow_succ xF j hjlt, if_neg (by simp [code, sk, xF, hcne])]; exact hO1⟩)
                (fun _ _ => le_rfl))
              (by
                rintro u ⟨hK, _, hCd1⟩
                rw [evalExpr_eq_nat_val u (base + 6) rCls hCd1 hK.2.2.2.2.2.1]; dsimp only
                simp only [bitLen_valOfNat]
                have hmax : max (2 * (1 + R * R * (2 * R + 8)) + 20 * (R + 2) + 40) 1 =
                    2 * (1 + R * R * (2 * R + 8)) + 20 * (R + 2) + 40 := Nat.max_eq_left (by omega)
                rw [hmax]
                have hAll : 2 * (2 * a * C + 5 * a + R + 6) + 2 * (2 * a * C + 5 * a + 4) +
                    (2 * (1 + R * R * (2 * R + 8)) + 20 * (R + 2) + 40) ≤
                    20 * (a + 2) * (R + 2) ^ 3 * (C + 2) := by
                  clear * -; ring_nf; omega
                linarith only [hsCode, hsCls, hAll])
          have h23 := detSpec_seq_chain hCode hIteIn
            (Post := fun _ u₃ => S3 u₃)
            (B := fun _ => 50 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
            (fun _ _ _ _ _ hp _ => hp)
            (fun _ _ _ _ => by clear * -; ring_nf; omega)
          have h123 := detSpec_seq_chain hSK h23
            (Post := fun _ u₃ => S3 u₃)
            (B := fun _ => 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
            (fun _ _ _ _ _ hp _ => hp)
            (fun _ _ _ _ => by
              set U := (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2
              have hR3 : 8 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
              have h70 : 70 * (a + 2) ^ 2 * (C + 2) ^ 2 ≤ 70 * U := by
                have h1 : (a + 2) ^ 2 * (C + 2) ^ 2 ≤ U := by
                  calc (a + 2) ^ 2 * (C + 2) ^ 2 = (a + 2) ^ 2 * 1 * (C + 2) ^ 2 := by ring
                    _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
                calc 70 * (a + 2) ^ 2 * (C + 2) ^ 2 = 70 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
                  _ ≤ 70 * U := Nat.mul_le_mul_left 70 h1
              have h50 : 50 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 50 * U := by ring
              have h130 : 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 130 * U := by ring
              have h1 : 1 ≤ U := by
                have hA2 : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
                have hC2 : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
                have : 4 * 8 * 4 ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA2 hR3) hC2
                omega
              omega)
          exact h123 e rfl
        refine detSpec_ite_const (Bt := 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) (Bf := 1)
          hTrue
          (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
            rintro e e₃ ⟨hS2, hcndE⟩ hEq _
            subst e₃
            have hisE : isE = false := by
              rw [evalExpr_var, hS2.2.2.2] at hcndE
              cases h : isE
              · rfl
              · simp [h, valOfNat] at hcndE
            exact ⟨hS2.1, by rw [hrow_succ xF j hjlt, if_neg (by simp [isE, xF, hisE])]; exact hS2.2.1⟩)
            (fun _ _ => le_rfl))
          (by
            rintro e hS2
            rw [evalExpr_var, hS2.2.2.2]; dsimp only
            simp only [bitLen_valOfNat]
            have h1 : (if isE then 1 else 0).size ≤ 1 := by cases isE <;> decide
            have hmax : max (130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) 1 =
                130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 :=
              Nat.max_eq_left (by
                have : 1 ≤ (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 := by
                  have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
                  have hR' : 8 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
                  have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
                  have : 4 * 8 * 4 ≤ (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 :=
                    Nat.mul_le_mul (Nat.mul_le_mul hA hR') hC'
                  omega
                have h130 : 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 =
                    130 * ((a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by ring
                omega)
            rw [hmax]
            have hU : 128 ≤ (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 := by
              have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
              have hR' : 8 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
              have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
              have : 4 * 8 * 4 ≤ (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul hA hR') hC'
              omega
            have h130 : 130 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 =
                130 * ((a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by ring
            have h140 : 140 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 =
                140 * ((a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := by ring
            omega)
      -- Step 4: increment y
      have hInc : DetSpec (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))
          S3 (fun _ e' => InvIn e' ∧ VIn e' < VIn e0) (fun _ => 2 * (R + 2) + 6) := by
        refine detSpec_weaken (detSpec_assign (base + 3) (.add (.var (base + 3)) (.const 1)) S3)
          (fun _ h => h) ?_ ?_
        · rintro e e' ⟨hK, hO1⟩ rfl _
          rw [evalExpr_add_one e (base + 3) hK.2.2.2.2.2.2.2.2.2]
          refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base + 3), hK.1],
            by simp [envSet_ne _ (by omega : rR ≠ base + 3), hK.2.1],
            by simp [envSet_ne _ (by omega : rPts ≠ base + 3), hK.2.2.1],
            by simp [envSet_ne _ (by omega : rCols ≠ base + 3), hK.2.2.2.1],
            by simp [envSet_ne _ (by omega : rPow24A ≠ base + 3), hK.2.2.2.2.1],
            by simp [envSet_ne _ (by omega : rCls ≠ base + 3), hK.2.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.2.2.2.1],
            j + 1, by omega, by simp,
            by simp [envSet_ne _ (by omega : rOut ≠ base + 3), hO1]⟩, ?_⟩
          simp only [VIn, envSet_self, hJ0, natOfVal_valOfNat]; omega
        · rintro e ⟨hK, _⟩
          rw [evalExpr_add_one e (base + 3) hK.2.2.2.2.2.2.2.2.2]
          simp only [bitLen_valOfNat]
          have : j.size ≤ R := le_trans (nat_size_mono' (le_of_lt hjlt)) (nat_size_le_self' R)
          omega
      have h34 := detSpec_seq_chain hIteOuter hInc
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 145 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by
          set U := (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2
          have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR3 : R + 2 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
          have h16 : 16 * (R + 2) ≤ U := by
            calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
              _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR3) hC'
          have h140 : 140 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 140 * U := by ring
          have h145 : 145 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 145 * U := by ring
          omega)
      have h234 := detSpec_seq_chain hDE h34
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 230 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by
          set U := (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2
          have hR3 : 8 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
          have h80 : 80 * (a + 2) ^ 2 * (C + 2) ^ 2 ≤ 80 * U := by
            have h1 : (a + 2) ^ 2 * (C + 2) ^ 2 ≤ U := by
              calc (a + 2) ^ 2 * (C + 2) ^ 2 = (a + 2) ^ 2 * 1 * (C + 2) ^ 2 := by ring
                _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
            calc 80 * (a + 2) ^ 2 * (C + 2) ^ 2 = 80 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by ring
              _ ≤ 80 * U := Nat.mul_le_mul_left 80 h1
          have h1 : 1 ≤ U := by
            have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
            have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
            have : 4 * 8 * 4 ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR3) hC'
            omega
          have h145 : 145 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 145 * U := by ring
          have h230 : 230 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 230 * U := by ring
          omega)
      have h1234 := detSpec_seq_chain hGetPy h234
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 250 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by
          set U := (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2
          have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR3 : R + 2 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
          have hPts : R * (2 + a * (C + 3)) ≤ U := by
            have h1 : 2 + a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
            calc R * (2 + a * (C + 3)) ≤ (R + 2) ^ 3 * ((a + 2) ^ 2 * (C + 2) ^ 2) :=
                  Nat.mul_le_mul (by omega) h1
              _ = U := by ring
          have h16 : 16 * (R + 2) ≤ U := by
            calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
              _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR3) hC'
          have h230 : 230 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 230 * U := by ring
          have h250 : 250 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 250 * U := by ring
          omega)
      exact h1234 e0 rfl
    have hInLoop := detSpec_while_uniform (eLt (.var (base + 3)) (.var rR)) _ InvIn VIn
      (fun _ => 250 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
      (252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
      (5 * R + 17)
      hInBody
      (by
        rintro e ⟨_, hR1, _, _, _, _, _, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 3) rR hJ1 hR1 hj
        have hsR := nat_size_le_self' R
        set U := (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2
        have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
        have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
        have hR3 : R + 2 ≤ (R + 2) ^ 3 := by clear * -; ring_nf; omega
        have h16 : 16 * (R + 2) ≤ U := by
          calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
            _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR3) hC'
        have h250 : 250 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 250 * U := by ring
        have h252 : 252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2 = 252 * U := by ring
        omega)
      (by
        rintro e ⟨_, hR1, _, _, _, _, _, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 3) rR hJ1 hR1 hj
        have hsR := nat_size_le_self' R; omega)
    -- Increment outer x after inner loop
    have hIncX : DetSpec (.assign base (.add (.var base) (.const 1)))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 3)) (.var rR))).1.toBool = false)
        (fun _ e' => InvOut e' ∧ VOut e' < VOut env) (fun _ => 2 * (R + 2) + 6) := by
      refine detSpec_weaken (detSpec_assign base (.add (.var base) (.const 1)) _)
        (fun _ _ => trivial) ?_ ?_
      · rintro e e' ⟨⟨hA1, hR1, hP1, hC1, hPow1, hCls1, hI1, _, _, j, hj, hJ1, hO1⟩, hcnd⟩ rfl _
        have hnlt : ¬ j < R := by
          rw [(evalExpr_eLt_nat e (base + 3) rR hJ1 hR1).1] at hcnd
          exact of_decide_eq_false hcnd
        have hjR : j = R := by omega
        subst hjR
        rw [← hout_succ i hilt] at hO1
        rw [evalExpr_add_one e base hI1]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rA ≠ base), hA1],
          by simp [envSet_ne _ (by omega : rR ≠ base), hR1],
          by simp [envSet_ne _ (by omega : rPts ≠ base), hP1],
          by simp [envSet_ne _ (by omega : rCols ≠ base), hC1],
          by simp [envSet_ne _ (by omega : rPow24A ≠ base), hPow1],
          by simp [envSet_ne _ (by omega : rCls ≠ base), hCls1],
          i + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base), hO1]⟩, ?_⟩
        simp only [VOut, envSet_self, hI, natOfVal_valOfNat]; omega
      · rintro e ⟨⟨_, _, _, _, _, _, hI1, _, _, _, _, _, _⟩, _⟩
        rw [evalExpr_add_one e base hI1]; simp only [bitLen_valOfNat]
        have : i.size ≤ R := le_trans (nat_size_mono' (le_of_lt hilt)) (nat_size_le_self' R)
        omega
    have hMid := detSpec_seq hInLoop hIncX
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun e => 1 + (VIn e * (252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) + (5 * R + 17)) +
        (2 * (R + 2) + 6))
      (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
    have hFull := detSpec_seq
      (detSpec_seqAssigns
        [(base + 1, .get (.var rPts) (.var base)),
         (base + 2, .get (.var rCols) (.var base)),
         (base + 3, .const 0)] (fun e => e = env))
      hMid
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 270 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg1 := evalExpr_get e rPts base (by rw [hLPts, valOfPts_eq_arr]) hI
        rw [valOfPts_getD C a R i hilt, ← valOfPts_eq_arr] at hg1
        have hg2 := evalExpr_get (envSet e (base + 1) (valOfPt (ptOf C a i))) rCols base
          (by rw [envSet_ne _ (by omega : rCols ≠ base + 1), hLCols, valOfList_eq_arr])
          (by rw [envSet_ne _ (by omega : base ≠ base + 1), hI])
        have hi_c : i < colsFull.length := by omega
        have hgetD : (colsFull.map valOfNat).getD i (.int 0) = valOfNat (col xF) := by
          simp [List.getD, hi_c, hcx_eq]
        rw [hgetD, ← valOfList_eq_arr] at hg2
        rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2,
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base + 3), envSet_ne _ (by omega : rA ≠ base + 2),
            envSet_ne _ (by omega : rA ≠ base + 1), hLA],
          by simp [envSet_ne _ (by omega : rR ≠ base + 3), envSet_ne _ (by omega : rR ≠ base + 2),
            envSet_ne _ (by omega : rR ≠ base + 1), hLR],
          by simp [envSet_ne _ (by omega : rPts ≠ base + 3), envSet_ne _ (by omega : rPts ≠ base + 2),
            envSet_ne _ (by omega : rPts ≠ base + 1), hLPts],
          by simp [envSet_ne _ (by omega : rCols ≠ base + 3), envSet_ne _ (by omega : rCols ≠ base + 2),
            envSet_ne _ (by omega : rCols ≠ base + 1), hLCols],
          by simp [envSet_ne _ (by omega : rPow24A ≠ base + 3), envSet_ne _ (by omega : rPow24A ≠ base + 2),
            envSet_ne _ (by omega : rPow24A ≠ base + 1), hLPow],
          by simp [envSet_ne _ (by omega : rCls ≠ base + 3), envSet_ne _ (by omega : rCls ≠ base + 2),
            envSet_ne _ (by omega : rCls ≠ base + 1), hLCls],
          by simp [hI],
          by simp,
          by simp,
          0, Nat.zero_le R, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 3), envSet_ne _ (by omega : rOut ≠ base + 2),
            envSet_ne _ (by omega : rOut ≠ base + 1), hO, rowEdges]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg1 := evalExpr_get e rPts base (by rw [hLPts, valOfPts_eq_arr]) hI
        rw [valOfPts_getD C a R i hilt, ← valOfPts_eq_arr] at hg1
        have hg2 := evalExpr_get (envSet e (base + 1) (valOfPt (ptOf C a i))) rCols base
          (by rw [envSet_ne _ (by omega : rCols ≠ base + 1), hLCols, valOfList_eq_arr])
          (by rw [envSet_ne _ (by omega : base ≠ base + 1), hI])
        rw [← valOfList_eq_arr] at hg2
        rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2,
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        simp only [VIn, envSet_self, natOfVal_valOfNat, Nat.sub_zero, bitLen_valOfNat]
        set U := (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2
        have hsi : i.size ≤ R := le_trans (nat_size_mono' (le_of_lt hilt)) (nat_size_le_self' R)
        have hLoopBd : R * (252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) ≤ 252 * U := by
          calc R * (252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2)
              ≤ (R + 2) * (252 * (a + 2) ^ 2 * (R + 2) ^ 3 * (C + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
            _ = 252 * U := by ring
        have hPtsBd : R * (2 + a * (C + 3)) ≤ U := by
          have h1 : 2 + a * (C + 3) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have h2 : R ≤ (R + 2) ^ 4 := by clear * -; ring_nf; omega
          calc R * (2 + a * (C + 3)) ≤ (R + 2) ^ 4 * ((a + 2) ^ 2 * (C + 2) ^ 2) := Nat.mul_le_mul h2 h1
            _ = U := by ring
        have hColsBd : R * (R + 3) ≤ U := by
          have h1 : R * (R + 3) ≤ (R + 2) ^ 4 := by clear * -; ring_nf; omega
          have h2 : 1 ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by clear * -; ring_nf; omega
          calc R * (R + 3) ≤ (R + 2) ^ 4 * ((a + 2) ^ 2 * (C + 2) ^ 2) :=
                le_trans h1 (Nat.le_mul_of_pos_right _ h2)
            _ = U := by ring
        have h16R : 16 * (R + 2) ≤ U := by
          have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
          have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
          have hR4 : R + 2 ≤ (R + 2) ^ 4 := by clear * -; ring_nf; omega
          calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
            _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR4) hC'
        have h270 : 270 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 = 270 * U := by ring
        omega)
    exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (eLt (.var base) (.var rR)) _ InvOut VOut
    (fun _ => 270 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
    (272 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
    (5 * R + 17)
    hOutBody
    (by
      rintro env ⟨_, hLR, _, _, _, _, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hi
      have hsR := nat_size_le_self' R
      set U := (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2
      have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      have hR4 : R + 2 ≤ (R + 2) ^ 4 := by clear * -; ring_nf; omega
      have h16 : 16 * (R + 2) ≤ U := by
        calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
          _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR4) hC'
      have h270 : 270 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 = 270 * U := by ring
      have h272 : 272 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2 = 272 * U := by ring
      omega)
    (by
      rintro env ⟨_, hLR, _, _, _, _, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rR hI hLR hi
      have hsR := nat_size_le_self' R; omega)
  refine detSpec_seq (detSpec_seqAssigns [(rOut, .emptyArr), (base, .const 0)] _) hOutLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLA, hLR, hLPts, hLCols, hLPow, hLCls⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rA ≠ base), envSet_ne _ hOutA.symm, hLA],
      by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hOutR.symm, hLR],
      by simp [envSet_ne _ (by omega : rPts ≠ base), envSet_ne _ hOutPts.symm, hLPts],
      by simp [envSet_ne _ (by omega : rCols ≠ base), envSet_ne _ hOutCols.symm, hLCols, colsFull],
      by simp [envSet_ne _ (by omega : rPow24A ≠ base), envSet_ne _ hOutPow.symm, hLPow],
      by simp [envSet_ne _ (by omega : rCls ≠ base), envSet_ne _ hOutCls.symm, hLCls],
      0, Nat.zero_le R, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base), outEdges, valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, hLR, _, _, _, _, i, hi, hI, hO⟩, hcnd⟩ _ _
    have hnlt : ¬ i < R := by
      rw [(evalExpr_eLt_nat env₂ base rR hI hLR).1] at hcnd
      exact of_decide_eq_false hcnd
    have hiR : i = R := by omega
    subst hiR; rw [hO, hout_full]
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [VOut, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    set U := (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2
    have hLoopBd : R * (272 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) ≤ 272 * U := by
      calc R * (272 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2)
          ≤ (R + 2) * (272 * (a + 2) ^ 2 * (R + 2) ^ 4 * (C + 2) ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 272 * U := by ring
    have h16R : 16 * (R + 2) ≤ U := by
      have hA : 4 ≤ (a + 2) ^ 2 := by clear * -; ring_nf; omega
      have hC' : 4 ≤ (C + 2) ^ 2 := by clear * -; ring_nf; omega
      have hR5 : R + 2 ≤ (R + 2) ^ 5 := by clear * -; ring_nf; omega
      calc 16 * (R + 2) = 4 * (R + 2) * 4 := by ring
        _ ≤ U := Nat.mul_le_mul (Nat.mul_le_mul hA hR5) hC'
    have h280 : 280 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 = 280 * U := by ring
    omega

/-- Compute `greedyBinColor B es` into `rOut` from `env rB = valOfNat B` and
`env rEs = valOfList valOfEdge es`. Modifies `rOut` and `base .. base + 16`. -/
def progGreedyBinColor (rB rEs rOut base : ℕ) : DetProg :=
  .seq (seqAssigns [(rOut, .emptyArr), (base, .len (.var rEs)), (base + 1, .const 0)])
    (.while (eLt (.var (base + 1)) (.var base))
      (.seq (seqAssigns
          [(base + 2, .get (.var rEs) (.var (base + 1))),
           (base + 12, .get (.var (base + 2)) (.const 0)),
           (base + 3, .mod (.var (base + 12)) (.var rB)),
           (base + 12, .get (.var (base + 2)) (.const 1)),
           (base + 4, .mod (.var (base + 12)) (.var rB)),
           (base + 5, .emptyArr),
           (base + 6, .const 0)])
        (.seq (.while (eLt (.var (base + 6)) (.var (base + 1)))
            (.seq (seqAssigns
                [(base + 7, .get (.var rOut) (.var (base + 6))),
                 (base + 8, .get (.var (base + 7)) (.const 0)),
                 (base + 9, .get (.var (base + 8)) (.const 0)),
                 (base + 9, .mod (.var (base + 9)) (.var rB)),
                 (base + 10, .get (.var (base + 8)) (.const 1)),
                 (base + 10, .mod (.var (base + 10)) (.var rB)),
                 (base + 12, .eq (.var (base + 3)) (.var (base + 9))),
                 (base + 13, .eq (.var (base + 4)) (.var (base + 10))),
                 (base + 11, .add (.var (base + 12)) (.var (base + 13)))])
              (.seq (.ite (.var (base + 11))
                  (seqAssigns
                    [(base + 12, .get (.var (base + 7)) (.const 1)),
                     (base + 5, .push (.var (base + 5)) (.var (base + 12)))])
                  .skip)
                (.assign (base + 6) (.add (.var (base + 6)) (.const 1))))))
          (.seq (progMex (base + 5) (base + 11) (base + 12))
            (seqAssigns
              [(base + 12, .emptyArr),
               (base + 12, .push (.var (base + 12)) (.var (base + 2))),
               (base + 12, .push (.var (base + 12)) (.var (base + 11))),
               (rOut, .push (.var rOut) (.var (base + 12))),
               (base + 1, .add (.var (base + 1)) (.const 1))])))))

lemma progGreedyBinColor_mods (rB rEs rOut base : ℕ) :
    (progGreedyBinColor rB rEs rOut base).mods ⊆ insert rOut (Finset.Ico base (base + 17)) := by
  intro r hr
  simp only [progGreedyBinColor, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty, or_false, or_assoc] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hMex | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | omega
    | (have := progMex_mods (base + 5) (base + 11) (base + 12) hMex
       simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega)

private lemma progGreedyBinColor_inner (rB rEs rOut base : ℕ)
    (hB : rB < base) (hEs : rEs < base) (hOut : rOut < base)
    {R : ℕ} (B : ℕ) (es : List (Fin R × Fin R)) (i : ℕ) (hilt : i < es.length) :
    let acc := (es.take i).foldl (greedyBinColorStep B) []
    let eCur := es[i]'hilt
    DetSpec
      (.while (eLt (.var (base + 6)) (.var (base + 1)))
        (.seq (seqAssigns
            [(base + 7, .get (.var rOut) (.var (base + 6))),
             (base + 8, .get (.var (base + 7)) (.const 0)),
             (base + 9, .get (.var (base + 8)) (.const 0)),
             (base + 9, .mod (.var (base + 9)) (.var rB)),
             (base + 10, .get (.var (base + 8)) (.const 1)),
             (base + 10, .mod (.var (base + 10)) (.var rB)),
             (base + 12, .eq (.var (base + 3)) (.var (base + 9))),
             (base + 13, .eq (.var (base + 4)) (.var (base + 10))),
             (base + 11, .add (.var (base + 12)) (.var (base + 13)))])
          (.seq (.ite (.var (base + 11))
              (seqAssigns
                [(base + 12, .get (.var (base + 7)) (.const 1)),
                 (base + 5, .push (.var (base + 5)) (.var (base + 12)))])
              .skip)
            (.assign (base + 6) (.add (.var (base + 6)) (.const 1))))))
      (fun e =>
        e rB = valOfNat B ∧ e rEs = valOfList valOfEdge es ∧ e base = valOfNat es.length ∧
        e (base + 1) = valOfNat i ∧ e rOut = valOfList valOfColoredEdge acc ∧
        e (base + 2) = valOfEdge eCur ∧
        e (base + 3) = valOfNat (eCur.1.1 % B) ∧ e (base + 4) = valOfNat (eCur.2.1 % B) ∧
        e (base + 6) = valOfNat 0 ∧ e (base + 5) = valOfList valOfNat [])
      (fun _ e' =>
        e' rB = valOfNat B ∧ e' rEs = valOfList valOfEdge es ∧ e' base = valOfNat es.length ∧
        e' (base + 1) = valOfNat i ∧ e' rOut = valOfList valOfColoredEdge acc ∧
        e' (base + 2) = valOfEdge eCur ∧
        e' (base + 5) = valOfList valOfNat
          ((acc.take i).filterMap fun p => if binConflict B eCur p.1 then some p.2 else none))
      (fun _ => i * (52 * (es.length + 2) ^ 2 * (R + 2) * (B + 2)) + (5 * es.length + 17)) := by
  dsimp only
  set L := es.length
  have hi : i ≤ L := le_of_lt hilt
  let accAt : ℕ → List ((Fin R × Fin R) × ℕ) := fun m =>
    (es.take m).foldl (greedyBinColorStep B) []
  have hacc_len : ∀ m ≤ L, (accAt m).length = m := fun m hm => by
    have h1 := greedyBinColor_foldl_length B (es.take m) []
    have hm' : m ≤ es.length := hm
    simpa [accAt, List.length_take, Nat.min_eq_left hm'] using h1
  have hacc_col : ∀ m ≤ L, ∀ p ∈ accAt m, p.2 ≤ L := fun m hm p hp => by
    have h1 := greedyBinColor_foldl_col_le B (es.take m) [] (by simp) p hp
    simp only [List.length_nil, zero_add, List.length_take] at h1
    omega
  have hbl_acc : ∀ m ≤ L, (valOfList valOfColoredEdge (accAt m)).bitLen ≤ 1 + L * (2 * R + L + 13) := by
    intro m hm
    have h1 := bitLen_valOfList_le (enc := valOfColoredEdge) (xs := accAt m) (B := 2 * R + L + 12)
      (fun p hp => le_trans (bitLen_valOfColoredEdge_le (hacc_col m hm p hp))
        (by have := nat_size_le_self' R; have := nat_size_le_self' L; omega))
    rw [hacc_len m hm] at h1
    have h2 : m * (1 + (2 * R + L + 12)) ≤ L * (2 * R + L + 13) := Nat.mul_le_mul hm (by omega)
    omega
  set eCur := es[i]'hilt
  set acc := accAt i
  have hacc_i_len : acc.length = i := hacc_len i hi
  let usedUpTo : ℕ → List ℕ := fun j =>
    (acc.take j).filterMap fun p => if binConflict B eCur p.1 then some p.2 else none
  have hused_len : ∀ j ≤ i, (usedUpTo j).length ≤ j := by
    intro j _
    have hgen : ∀ (l : List ((Fin R × Fin R) × ℕ)) (f : ((Fin R × Fin R) × ℕ) → Option ℕ),
        (l.filterMap f).length ≤ l.length := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases f x with
        | none => exact le_trans ih (Nat.le_succ _)
        | some _ => simp; omega
    exact le_trans (hgen _ _) (by simp)
  have hused_le_L : ∀ j ≤ i, ∀ u ∈ usedUpTo j, u ≤ L := by
    intro j _ u hu
    simp only [usedUpTo, List.mem_filterMap] at hu
    obtain ⟨p, hp, hsome⟩ := hu
    split_ifs at hsome with hcf
    injection hsome with hpeq; subst hpeq
    exact hacc_col i hi p (List.mem_of_mem_take hp)
  have hbl_used : ∀ j ≤ i, (valOfList valOfNat (usedUpTo j)).bitLen ≤ 1 + L * (L + 3) := by
    intro j hj
    have h1 := bitLen_list_nat_le (usedUpTo j) L (hused_le_L j hj)
    have h2 := hused_len j hj
    have h3 : (usedUpTo j).length * (L.size + 3) ≤ L * (L + 3) :=
      Nat.mul_le_mul (by omega) (by have := nat_size_le_self' L; omega)
    omega
  set InvIn : (ℕ → Val) → Prop := fun e =>
    e rB = valOfNat B ∧ e rEs = valOfList valOfEdge es ∧ e base = valOfNat L ∧
    e (base + 1) = valOfNat i ∧ e rOut = valOfList valOfColoredEdge acc ∧
    e (base + 2) = valOfEdge eCur ∧
    e (base + 3) = valOfNat (eCur.1.1 % B) ∧ e (base + 4) = valOfNat (eCur.2.1 % B) ∧
    ∃ j ≤ i, e (base + 6) = valOfNat j ∧ e (base + 5) = valOfList valOfNat (usedUpTo j)
  set VIn : (ℕ → Val) → ℕ := fun e =>
    match natOfVal (e (base + 6)) with
    | some j => i - j
    | none => 0
  have hInBody : DetSpec
        (.seq (seqAssigns
            [(base + 7, .get (.var rOut) (.var (base + 6))),
             (base + 8, .get (.var (base + 7)) (.const 0)),
             (base + 9, .get (.var (base + 8)) (.const 0)),
             (base + 9, .mod (.var (base + 9)) (.var rB)),
             (base + 10, .get (.var (base + 8)) (.const 1)),
             (base + 10, .mod (.var (base + 10)) (.var rB)),
             (base + 12, .eq (.var (base + 3)) (.var (base + 9))),
             (base + 13, .eq (.var (base + 4)) (.var (base + 10))),
             (base + 11, .add (.var (base + 12)) (.var (base + 13)))])
          (.seq (.ite (.var (base + 11))
              (seqAssigns
                [(base + 12, .get (.var (base + 7)) (.const 1)),
                 (base + 5, .push (.var (base + 5)) (.var (base + 12)))])
              .skip)
            (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 6)) (.var (base + 1)))).1.toBool = true)
        (fun e e' => InvIn e' ∧ VIn e' < VIn e)
        (fun _ => 50 * (L + 2) ^ 2 * (R + 2) * (B + 2)) := by
      intro e0 ⟨⟨hB0, hEs0, hL0, hI0, hO0, hE0, hLe0, hRe0, j, hj, hJ0, hU0⟩, hcnd0⟩
      have hjlt : j < i := by
        rw [(evalExpr_eLt_nat e0 (base + 6) (base + 1) hJ0 hI0).1] at hcnd0
        exact of_decide_eq_true hcnd0
      have hjacc : j < acc.length := by omega
      set pj := acc[j]'hjacc
      have hpj_col : pj.2 ≤ L := hacc_col i hi pj (List.getElem_mem hjacc)
      set cfL : ℕ := if eCur.1.1 % B = pj.1.1.1 % B then 1 else 0
      set cfR : ℕ := if eCur.2.1 % B = pj.1.2.1 % B then 1 else 0
      have hcf_iff : (cfL + cfR ≠ 0) ↔ binConflict B eCur pj.1 = true := by
        simp only [cfL, cfR, binConflict, decide_eq_true_eq]
        split_ifs <;> simp_all
      have hused_succ : usedUpTo (j + 1) =
          if binConflict B eCur pj.1 then usedUpTo j ++ [pj.2] else usedUpTo j := by
        simp only [usedUpTo, List.take_succ_eq_append_getElem hjacc, List.filterMap_append,
          List.filterMap_cons, List.filterMap_nil, pj]
        split_ifs with h <;> simp
      let KeepI : (ℕ → Val) → Prop := fun e =>
        e rB = valOfNat B ∧ e rEs = valOfList valOfEdge es ∧ e base = valOfNat L ∧
        e (base + 1) = valOfNat i ∧ e rOut = valOfList valOfColoredEdge acc ∧
        e (base + 2) = valOfEdge eCur ∧
        e (base + 3) = valOfNat (eCur.1.1 % B) ∧ e (base + 4) = valOfNat (eCur.2.1 % B) ∧
        e (base + 6) = valOfNat j
      let M1 : (ℕ → Val) → Prop := fun e =>
        KeepI e ∧ e (base + 5) = valOfList valOfNat (usedUpTo j) ∧
        e (base + 7) = valOfColoredEdge pj ∧ e (base + 11) = valOfNat (cfL + cfR)
      let M2 : (ℕ → Val) → Prop := fun e =>
        KeepI e ∧ e (base + 5) = valOfList valOfNat (usedUpTo (j + 1))
      set prepList : List (ℕ × Expr) :=
        [(base + 7, .get (.var rOut) (.var (base + 6))),
         (base + 8, .get (.var (base + 7)) (.const 0)),
         (base + 9, .get (.var (base + 8)) (.const 0)),
         (base + 9, .mod (.var (base + 9)) (.var rB)),
         (base + 10, .get (.var (base + 8)) (.const 1)),
         (base + 10, .mod (.var (base + 10)) (.var rB)),
         (base + 12, .eq (.var (base + 3)) (.var (base + 9))),
         (base + 13, .eq (.var (base + 4)) (.var (base + 10))),
         (base + 11, .add (.var (base + 12)) (.var (base + 13)))]
      have hPrep : DetSpec (seqAssigns prepList) (fun e => e = e0) (fun _ e₁ => M1 e₁)
          (fun _ => 30 * (L + 2) ^ 2 * (R + 2) * (B + 2)) := by
        refine detSpec_weaken (detSpec_seqAssigns prepList _) (fun _ _ => trivial) ?_ ?_
        · rintro e e₁ hEq rfl _
          subst hEq
          have hg1 := evalExpr_get e rOut (base + 6) (by rw [hO0, valOfList_eq_arr]) hJ0
          have hgetD1 : (acc.map valOfColoredEdge).getD j (.int 0) = valOfColoredEdge pj := by
            simp [List.getD, hjacc, pj]
          rw [hgetD1, ← valOfList_eq_arr] at hg1
          set u1 := envSet e (base + 7) (valOfColoredEdge pj)
          have hg2 := evalExpr_get_zero' u1 (base + 7)
            (by dsimp only [u1]; rw [envSet_self]; rfl)
          have hgetD2 : ([valOfEdge pj.1, valOfNat pj.2]).getD 0 (.int 0) = valOfEdge pj.1 := rfl
          rw [hgetD2] at hg2
          set u2 := envSet u1 (base + 8) (valOfEdge pj.1)
          have hg3 := evalExpr_get_zero' u2 (base + 8)
            (by dsimp only [u2]; rw [envSet_self]; rfl)
          have hgetD3 : ([valOfNat pj.1.1.1, valOfNat pj.1.2.1]).getD 0 (.int 0) = valOfNat pj.1.1.1 := rfl
          rw [hgetD3] at hg3
          set u3 := envSet u2 (base + 9) (valOfNat pj.1.1.1)
          have hm1 := evalExpr_mod_nat u3 (base + 9) rB
            (by dsimp only [u3]; rw [envSet_self])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 9),
                envSet_ne _ (by omega : rB ≠ base + 8), envSet_ne _ (by omega : rB ≠ base + 7), hB0])
          set u4 := envSet u3 (base + 9) (valOfNat (pj.1.1.1 % B))
          have hg4 := evalExpr_get_one' u4 (base + 8)
            (by dsimp only [u4, u3, u2]; rw [envSet_ne _ (by omega : base + 8 ≠ base + 9),
                envSet_ne _ (by omega : base + 8 ≠ base + 9), envSet_self]; rfl)
          have hgetD4 : ([valOfNat pj.1.1.1, valOfNat pj.1.2.1]).getD 1 (.int 0) = valOfNat pj.1.2.1 := rfl
          rw [hgetD4] at hg4
          set u5 := envSet u4 (base + 10) (valOfNat pj.1.2.1)
          have hm2 := evalExpr_mod_nat u5 (base + 10) rB
            (by dsimp only [u5]; rw [envSet_self])
            (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 10),
                envSet_ne _ (by omega : rB ≠ base + 9), envSet_ne _ (by omega : rB ≠ base + 9),
                envSet_ne _ (by omega : rB ≠ base + 8), envSet_ne _ (by omega : rB ≠ base + 7), hB0])
          set u6 := envSet u5 (base + 10) (valOfNat (pj.1.2.1 % B))
          have heq1 := evalExpr_eq_nat_val u6 (base + 3) (base + 9)
            (by dsimp only [u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 10),
                envSet_ne _ (by omega : base + 3 ≠ base + 10), envSet_ne _ (by omega : base + 3 ≠ base + 9),
                envSet_ne _ (by omega : base + 3 ≠ base + 9), envSet_ne _ (by omega : base + 3 ≠ base + 8),
                envSet_ne _ (by omega : base + 3 ≠ base + 7), hLe0])
            (by dsimp only [u6, u5, u4]; rw [envSet_ne _ (by omega : base + 9 ≠ base + 10),
                envSet_ne _ (by omega : base + 9 ≠ base + 10), envSet_self])
          set u7 := envSet u6 (base + 12) (valOfNat cfL)
          have heq2 := evalExpr_eq_nat_val u7 (base + 4) (base + 10)
            (by dsimp only [u7, u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 12),
                envSet_ne _ (by omega : base + 4 ≠ base + 10), envSet_ne _ (by omega : base + 4 ≠ base + 10),
                envSet_ne _ (by omega : base + 4 ≠ base + 9), envSet_ne _ (by omega : base + 4 ≠ base + 9),
                envSet_ne _ (by omega : base + 4 ≠ base + 8), envSet_ne _ (by omega : base + 4 ≠ base + 7), hRe0])
            (by dsimp only [u7, u6]; rw [envSet_ne _ (by omega : base + 10 ≠ base + 12), envSet_self])
          set u8 := envSet u7 (base + 13) (valOfNat cfR)
          have hadd := evalExpr_add_nat u8 (base + 12) (base + 13)
            (by dsimp only [u8, u7]; rw [envSet_ne _ (by omega : base + 12 ≠ base + 13), envSet_self])
            (by dsimp only [u8]; rw [envSet_self])
          simp only [prepList]
          rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hg3,
            evalAssigns_cons_eq hm1, evalAssigns_cons_eq hg4, evalAssigns_cons_eq hm2,
            evalAssigns_cons_eq heq1, evalAssigns_cons_eq heq2, evalAssigns_singleton_eq hadd]
          dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]
          exact ⟨⟨by simp [envSet_ne _ (by omega : rB ≠ base + 11), envSet_ne _ (by omega : rB ≠ base + 13),
              envSet_ne _ (by omega : rB ≠ base + 12), envSet_ne _ (by omega : rB ≠ base + 10),
              envSet_ne _ (by omega : rB ≠ base + 9), envSet_ne _ (by omega : rB ≠ base + 8),
              envSet_ne _ (by omega : rB ≠ base + 7), hB0],
            by simp [envSet_ne _ (by omega : rEs ≠ base + 11), envSet_ne _ (by omega : rEs ≠ base + 13),
              envSet_ne _ (by omega : rEs ≠ base + 12), envSet_ne _ (by omega : rEs ≠ base + 10),
              envSet_ne _ (by omega : rEs ≠ base + 9), envSet_ne _ (by omega : rEs ≠ base + 8),
              envSet_ne _ (by omega : rEs ≠ base + 7), hEs0],
            by simp [hL0],
            by simp [hI0],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 11), envSet_ne _ (by omega : rOut ≠ base + 13),
              envSet_ne _ (by omega : rOut ≠ base + 12), envSet_ne _ (by omega : rOut ≠ base + 10),
              envSet_ne _ (by omega : rOut ≠ base + 9), envSet_ne _ (by omega : rOut ≠ base + 8),
              envSet_ne _ (by omega : rOut ≠ base + 7), hO0],
            by simp [hE0],
            by simp [hLe0],
            by simp [hRe0],
            by simp [hJ0]⟩,
            by simp [hU0],
            by simp,
            by simp⟩
        · rintro e hEq; subst hEq
          have hg1 := evalExpr_get e rOut (base + 6) (by rw [hO0, valOfList_eq_arr]) hJ0
          have hgetD1 : (acc.map valOfColoredEdge).getD j (.int 0) = valOfColoredEdge pj := by
            simp [List.getD, hjacc, pj]
          rw [hgetD1, ← valOfList_eq_arr] at hg1
          set u1 := envSet e (base + 7) (valOfColoredEdge pj)
          have hg2 := evalExpr_get_zero' u1 (base + 7)
            (by dsimp only [u1]; rw [envSet_self]; rfl)
          have hgetD2 : ([valOfEdge pj.1, valOfNat pj.2]).getD 0 (.int 0) = valOfEdge pj.1 := rfl
          rw [hgetD2] at hg2
          set u2 := envSet u1 (base + 8) (valOfEdge pj.1)
          have hg3 := evalExpr_get_zero' u2 (base + 8)
            (by dsimp only [u2]; rw [envSet_self]; rfl)
          have hgetD3 : ([valOfNat pj.1.1.1, valOfNat pj.1.2.1]).getD 0 (.int 0) = valOfNat pj.1.1.1 := rfl
          rw [hgetD3] at hg3
          set u3 := envSet u2 (base + 9) (valOfNat pj.1.1.1)
          have hm1 := evalExpr_mod_nat u3 (base + 9) rB
            (by dsimp only [u3]; rw [envSet_self])
            (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 9),
                envSet_ne _ (by omega : rB ≠ base + 8), envSet_ne _ (by omega : rB ≠ base + 7), hB0])
          set u4 := envSet u3 (base + 9) (valOfNat (pj.1.1.1 % B))
          have hg4 := evalExpr_get_one' u4 (base + 8)
            (by dsimp only [u4, u3, u2]; rw [envSet_ne _ (by omega : base + 8 ≠ base + 9),
                envSet_ne _ (by omega : base + 8 ≠ base + 9), envSet_self]; rfl)
          have hgetD4 : ([valOfNat pj.1.1.1, valOfNat pj.1.2.1]).getD 1 (.int 0) = valOfNat pj.1.2.1 := rfl
          rw [hgetD4] at hg4
          set u5 := envSet u4 (base + 10) (valOfNat pj.1.2.1)
          have hm2 := evalExpr_mod_nat u5 (base + 10) rB
            (by dsimp only [u5]; rw [envSet_self])
            (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 10),
                envSet_ne _ (by omega : rB ≠ base + 9), envSet_ne _ (by omega : rB ≠ base + 9),
                envSet_ne _ (by omega : rB ≠ base + 8), envSet_ne _ (by omega : rB ≠ base + 7), hB0])
          set u6 := envSet u5 (base + 10) (valOfNat (pj.1.2.1 % B))
          have heq1 := evalExpr_eq_nat_val u6 (base + 3) (base + 9)
            (by dsimp only [u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 10),
                envSet_ne _ (by omega : base + 3 ≠ base + 10), envSet_ne _ (by omega : base + 3 ≠ base + 9),
                envSet_ne _ (by omega : base + 3 ≠ base + 9), envSet_ne _ (by omega : base + 3 ≠ base + 8),
                envSet_ne _ (by omega : base + 3 ≠ base + 7), hLe0])
            (by dsimp only [u6, u5, u4]; rw [envSet_ne _ (by omega : base + 9 ≠ base + 10),
                envSet_ne _ (by omega : base + 9 ≠ base + 10), envSet_self])
          set u7 := envSet u6 (base + 12) (valOfNat cfL)
          have heq2 := evalExpr_eq_nat_val u7 (base + 4) (base + 10)
            (by dsimp only [u7, u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 12),
                envSet_ne _ (by omega : base + 4 ≠ base + 10), envSet_ne _ (by omega : base + 4 ≠ base + 10),
                envSet_ne _ (by omega : base + 4 ≠ base + 9), envSet_ne _ (by omega : base + 4 ≠ base + 9),
                envSet_ne _ (by omega : base + 4 ≠ base + 8), envSet_ne _ (by omega : base + 4 ≠ base + 7), hRe0])
            (by dsimp only [u7, u6]; rw [envSet_ne _ (by omega : base + 10 ≠ base + 12), envSet_self])
          set u8 := envSet u7 (base + 13) (valOfNat cfR)
          have hadd := evalExpr_add_nat u8 (base + 12) (base + 13)
            (by dsimp only [u8, u7]; rw [envSet_ne _ (by omega : base + 12 ≠ base + 13), envSet_self])
            (by dsimp only [u8]; rw [envSet_self])
          simp only [prepList]
          rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hg3,
            evalAssigns_cons_eq hm1, evalAssigns_cons_eq hg4, evalAssigns_cons_eq hm2,
            evalAssigns_cons_eq heq1, evalAssigns_cons_eq heq2, evalAssigns_singleton_eq hadd]
          dsimp only
          have hblA := hbl_acc i hi
          have hblP : (Val.arr [valOfEdge pj.1, valOfNat pj.2]).bitLen ≤ 2 * R + L + 12 := by
            have := bitLen_valOfColoredEdge_le hpj_col
            have hsR := nat_size_le_self' R; have hsL := nat_size_le_self' L
            simpa [valOfColoredEdge, valOfPair] using le_trans this (by omega)
          have hblE : (Val.arr [valOfNat pj.1.1.1, valOfNat pj.1.2.1]).bitLen ≤ 2 * R + 7 := by
            have := bitLen_valOfEdge_le pj.1; have hsR := nat_size_le_self' R
            simpa [valOfEdge, valOfPair] using le_trans this (by omega)
          have hsj : j.size ≤ L := le_trans (nat_size_mono' (by omega : j ≤ L)) (nat_size_le_self' L)
          have hsB : B.size ≤ B := nat_size_le_self' B
          have hsP1 : pj.1.1.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt pj.1.1.2)) (nat_size_le_self' R)
          have hsP2 : pj.1.2.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt pj.1.2.2)) (nat_size_le_self' R)
          have hsM1 : (pj.1.1.1 % B).size ≤ R := le_trans (nat_size_mono' (Nat.mod_le _ _)) hsP1
          have hsM2 : (pj.1.2.1 % B).size ≤ R := le_trans (nat_size_mono' (Nat.mod_le _ _)) hsP2
          have hsE1 : (eCur.1.1 % B).size ≤ R :=
            le_trans (nat_size_mono' (le_trans (Nat.mod_le _ _) (le_of_lt eCur.1.2))) (nat_size_le_self' R)
          have hsE2 : (eCur.2.1 % B).size ≤ R :=
            le_trans (nat_size_mono' (le_trans (Nat.mod_le _ _) (le_of_lt eCur.2.2))) (nat_size_le_self' R)
          have hscL : cfL.size ≤ 1 := by simp only [cfL]; split_ifs <;> decide
          have hscR : cfR.size ≤ 1 := by simp only [cfR]; split_ifs <;> decide
          have h0 : (0 : ℕ).size = 0 := by decide
          have h1 : (1 : ℕ).size = 1 := by decide
          simp only [bitLen_valOfNat]
          rw [h0, h1]
          have hMul1 : (pj.1.1.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hMul2 : (pj.1.2.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          have hAll : 8 + (2 * (1 + L * (2 * R + L + 13)) + 2 * (L + 2)) +
              (2 * (2 * R + L + 12) + 4) + (2 * (2 * R + 7) + 4) +
              ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (2 * (2 * R + 7) + 6) +
              ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (2 * (R + 2) + 2 * (R + 2)) +
              (2 * (R + 2) + 2 * (R + 2)) + (6 + 6) ≤
              30 * (L + 2) ^ 2 * (R + 2) * (B + 2) := by
            clear * -; ring_nf; omega
          linarith only [hblA, hblP, hblE, hsj, hsB, hsP1, hsP2, hsM1, hsM2, hsE1, hsE2,
            hscL, hscR, hMul1, hMul2, hAll]
      have hIte : DetSpec
          (.ite (.var (base + 11))
            (seqAssigns
              [(base + 12, .get (.var (base + 7)) (.const 1)),
               (base + 5, .push (.var (base + 5)) (.var (base + 12)))])
            .skip)
          M1 (fun _ e₂ => M2 e₂)
          (fun _ => 10 * (L + 2) ^ 2 * (R + 2) * (B + 2)) := by
        refine detSpec_ite_const
          (Bt := 1 + (2 * (2 * R + L + 12) + 6) + (2 * (1 + L * (L + 3)) + 2 * (L + 2))) (Bf := 1)
          (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
            rintro e e₂ ⟨⟨hK, hU1, hP1, hCf1⟩, hcnd⟩ rfl _
            have hcf : binConflict B eCur pj.1 = true := by
              rw [evalExpr_var, hCf1] at hcnd
              apply hcf_iff.mp
              intro h0; simp [h0, valOfNat] at hcnd
            have hg := evalExpr_get_one' e (base + 7) (by rw [hP1]; rfl)
            have hgetD : ([valOfEdge pj.1, valOfNat pj.2]).getD 1 (.int 0) = valOfNat pj.2 := rfl
            rw [hgetD] at hg
            have hp := evalExpr_push_var (envSet e (base + 12) (valOfNat pj.2)) (base + 5) (base + 12)
              (v := valOfNat pj.2)
              (by rw [envSet_ne _ (by omega : base + 5 ≠ base + 12), hU1, valOfList_eq_arr])
              (by simp)
            rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]
            refine ⟨⟨by simp [envSet_ne _ (by omega : rB ≠ base + 5), envSet_ne _ (by omega : rB ≠ base + 12), hK.1],
              by simp [envSet_ne _ (by omega : rEs ≠ base + 5), envSet_ne _ (by omega : rEs ≠ base + 12), hK.2.1],
              by simp [hK.2.2.1],
              by simp [hK.2.2.2.1],
              by simp [envSet_ne _ (by omega : rOut ≠ base + 5), envSet_ne _ (by omega : rOut ≠ base + 12), hK.2.2.2.2.1],
              by simp [hK.2.2.2.2.2.1],
              by simp [hK.2.2.2.2.2.2.1],
              by simp [hK.2.2.2.2.2.2.2.1],
              by simp [hK.2.2.2.2.2.2.2.2]⟩, ?_⟩
            simp only [envSet_self]
            rw [hused_succ, if_pos hcf, valOfList_eq_arr, List.map_append, List.map_singleton])
            (by
              rintro e ⟨⟨_, hU1, hP1, _⟩, _⟩
              have hg := evalExpr_get_one' e (base + 7) (by rw [hP1]; rfl)
              have hgetD : ([valOfEdge pj.1, valOfNat pj.2]).getD 1 (.int 0) = valOfNat pj.2 := rfl
              rw [hgetD] at hg
              have hp := evalExpr_push_var (envSet e (base + 12) (valOfNat pj.2)) (base + 5) (base + 12)
                (v := valOfNat pj.2)
                (by rw [envSet_ne _ (by omega : base + 5 ≠ base + 12), hU1, valOfList_eq_arr])
                (by simp)
              rw [← valOfList_eq_arr] at hp
              rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]; dsimp only
              have hblP : (Val.arr [valOfEdge pj.1, valOfNat pj.2]).bitLen ≤ 2 * R + L + 12 := by
                have := bitLen_valOfColoredEdge_le hpj_col
                have hsR := nat_size_le_self' R; have hsL := nat_size_le_self' L
                simpa [valOfColoredEdge, valOfPair] using le_trans this (by omega)
              have hblU := hbl_used j hj
              have hsc : pj.2.size ≤ L := le_trans (nat_size_mono' hpj_col) (nat_size_le_self' L)
              have h1 : (1 : ℕ).size = 1 := by decide
              simp only [bitLen_valOfNat]; rw [h1]; omega))
          (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
            rintro e e₂ ⟨⟨hK, hU1, _, hCf1⟩, hcnd⟩ hEq _
            subst e₂
            have hncf : binConflict B eCur pj.1 = false := by
              rw [evalExpr_var, hCf1] at hcnd
              have h0 : cfL + cfR = 0 := by
                by_contra hne; simp [valOfNat, Val.toBool] at hcnd; omega
              cases h : binConflict B eCur pj.1
              · rfl
              · exact absurd h0 (hcf_iff.mpr h)
            exact ⟨hK, by rw [hused_succ, if_neg (by simp [hncf])]; exact hU1⟩)
            (fun _ _ => le_rfl))
          (by
            rintro e ⟨_, _, _, hCf1⟩
            rw [evalExpr_var, hCf1]; dsimp only; simp only [bitLen_valOfNat]
            have hcfSz : (cfL + cfR).size ≤ 2 := by
              have : cfL + cfR ≤ 2 := by simp only [cfL, cfR]; split_ifs <;> omega
              exact le_trans (nat_size_mono' this) (by decide)
            have hmax : max (1 + (2 * (2 * R + L + 12) + 6) + (2 * (1 + L * (L + 3)) + 2 * (L + 2))) 1 =
                1 + (2 * (2 * R + L + 12) + 6) + (2 * (1 + L * (L + 3)) + 2 * (L + 2)) :=
              Nat.max_eq_left (by omega)
            rw [hmax]
            have hAll : 4 + (1 + (2 * (2 * R + L + 12) + 6) + (2 * (1 + L * (L + 3)) + 2 * (L + 2))) ≤
                10 * (L + 2) ^ 2 * (R + 2) * (B + 2) := by
              clear * -; ring_nf; omega
            omega)
      have hInc : DetSpec (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))
          M2 (fun _ e' => InvIn e' ∧ VIn e' < VIn e0) (fun _ => 2 * (L + 2) + 6) := by
        refine detSpec_weaken (detSpec_assign (base + 6) (.add (.var (base + 6)) (.const 1)) M2)
          (fun _ h => h) ?_ ?_
        · rintro e e' ⟨hK, hU1⟩ rfl _
          rw [evalExpr_add_one e (base + 6) hK.2.2.2.2.2.2.2.2]
          refine ⟨⟨by simp [envSet_ne _ (by omega : rB ≠ base + 6), hK.1],
            by simp [envSet_ne _ (by omega : rEs ≠ base + 6), hK.2.1],
            by simp [hK.2.2.1],
            by simp [hK.2.2.2.1],
            by simp [envSet_ne _ (by omega : rOut ≠ base + 6), hK.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.2.1],
            by simp [hK.2.2.2.2.2.2.2.1],
            j + 1, by omega, by simp,
            by simp [hU1]⟩, ?_⟩
          simp only [VIn, envSet_self, hJ0, natOfVal_valOfNat]; omega
        · rintro e ⟨hK, _⟩
          rw [evalExpr_add_one e (base + 6) hK.2.2.2.2.2.2.2.2]; simp only [bitLen_valOfNat]
          have : j.size ≤ L := le_trans (nat_size_mono' (by omega : j ≤ L)) (nat_size_le_self' L)
          omega
      have h23 := detSpec_seq_chain hIte hInc
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 15 * (L + 2) ^ 2 * (R + 2) * (B + 2))
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by clear * -; ring_nf; omega)
      have h123 := detSpec_seq_chain hPrep h23
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 50 * (L + 2) ^ 2 * (R + 2) * (B + 2))
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by clear * -; ring_nf; omega)
      exact h123 e0 rfl
  have hInLoop := detSpec_while_uniform (eLt (.var (base + 6)) (.var (base + 1))) _ InvIn VIn
    (fun _ => 50 * (L + 2) ^ 2 * (R + 2) * (B + 2))
    (52 * (L + 2) ^ 2 * (R + 2) * (B + 2))
    (5 * L + 17)
    hInBody
    (by
      rintro e ⟨_, _, _, hI1, _, _, _, _, j, hj, hJ1, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le e (base + 6) (base + 1) hJ1 hI1 hj
      have hsi : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
      have hG : 5 * L + 17 ≤ 2 * ((L + 2) ^ 2 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
      have h50 : 50 * (L + 2) ^ 2 * (R + 2) * (B + 2) = 50 * ((L + 2) ^ 2 * (R + 2) * (B + 2)) := by ring
      have h52 : 52 * (L + 2) ^ 2 * (R + 2) * (B + 2) = 52 * ((L + 2) ^ 2 * (R + 2) * (B + 2)) := by ring
      omega)
    (by
      rintro e ⟨_, _, _, hI1, _, _, _, _, j, hj, hJ1, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le e (base + 6) (base + 1) hJ1 hI1 hj
      have hsi : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
      omega)
  refine detSpec_weaken hInLoop
    (fun e ⟨hB1, hEs1, hL1, hI1, hO1, hE1, hLe1, hRe1, hJ1, hU1⟩ =>
      ⟨hB1, hEs1, hL1, hI1, hO1, hE1, hLe1, hRe1, 0, Nat.zero_le i, hJ1, by simpa [usedUpTo] using hU1⟩)
    (fun _ e _ ⟨⟨hB1, hEs1, hL1, hI1, hO1, hE1, _, _, j, hj, hJ1, hU1⟩, hcnd⟩ _ => by
      have hnlt : ¬ j < i := by
        rw [(evalExpr_eLt_nat e (base + 6) (base + 1) hJ1 hI1).1] at hcnd
        exact of_decide_eq_false hcnd
      have hji : j = i := by omega
      subst hji; exact ⟨hB1, hEs1, hL1, hI1, hO1, hE1, hU1⟩)
    (fun e ⟨_, _, _, _, _, _, _, _, hJ1, _⟩ => by
      simp only [VIn, hJ1, natOfVal_valOfNat, Nat.sub_zero]; exact le_rfl)

theorem progGreedyBinColor_spec (rB rEs rOut base : ℕ)
    (hB : rB < base) (hEs : rEs < base) (hOut : rOut < base)
    (hOutB : rOut ≠ rB) (hOutEs : rOut ≠ rEs)
    {R : ℕ} (B : ℕ) (es : List (Fin R × Fin R)) :
    DetSpec (progGreedyBinColor rB rEs rOut base)
      (fun env => env rB = valOfNat B ∧ env rEs = valOfList valOfEdge es)
      (fun _ env' => env' rOut = valOfList valOfColoredEdge (greedyBinColor B es))
      (fun _ => 150 * (es.length + 2) ^ 5 * (R + 2) * (B + 2)) := by
  set L := es.length
  let accAt : ℕ → List ((Fin R × Fin R) × ℕ) := fun i =>
    (es.take i).foldl (greedyBinColorStep B) []
  have hacc_len : ∀ i ≤ L, (accAt i).length = i := fun i hi => by
    have h1 := greedyBinColor_foldl_length B (es.take i) []
    have hi' : i ≤ es.length := hi
    simpa [accAt, List.length_take, Nat.min_eq_left hi'] using h1
  have hacc_col : ∀ i ≤ L, ∀ p ∈ accAt i, p.2 ≤ L := fun i hi p hp => by
    have h1 := greedyBinColor_foldl_col_le B (es.take i) [] (by simp) p hp
    simp only [List.length_nil, zero_add, List.length_take] at h1
    omega
  have hacc_full : accAt L = greedyBinColor B es := by
    simp [accAt, greedyBinColor, L]
  have hacc_succ : ∀ (i : ℕ) (hi : i < L),
      accAt (i + 1) = greedyBinColorStep B (accAt i) (es[i]'hi) := by
    intro i hi
    have hi' : i < es.length := hi
    simp only [accAt, List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  have hbl_es : (valOfList valOfEdge es).bitLen ≤ 1 + L * (2 * R + 8) := by
    have h1 := bitLen_valOfList_le (enc := valOfEdge) (xs := es) (B := 2 * R + 7)
      (fun e _ => le_trans (bitLen_valOfEdge_le e) (by have := nat_size_le_self' R; omega))
    simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h1
  have hbl_acc : ∀ i ≤ L, (valOfList valOfColoredEdge (accAt i)).bitLen ≤ 1 + L * (2 * R + L + 13) := by
    intro i hi
    have h1 := bitLen_valOfList_le (enc := valOfColoredEdge) (xs := accAt i) (B := 2 * R + L + 12)
      (fun p hp => le_trans (bitLen_valOfColoredEdge_le (hacc_col i hi p hp))
        (by have := nat_size_le_self' R; have := nat_size_le_self' L; omega))
    rw [hacc_len i hi] at h1
    have h2 : i * (1 + (2 * R + L + 12)) ≤ L * (2 * R + L + 13) := Nat.mul_le_mul hi (by omega)
    omega
  set InvOut : (ℕ → Val) → Prop := fun env =>
    env rB = valOfNat B ∧ env rEs = valOfList valOfEdge es ∧ env base = valOfNat L ∧
    ∃ i ≤ L, env (base + 1) = valOfNat i ∧ env rOut = valOfList valOfColoredEdge (accAt i)
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 1)) with
    | some i => L - i
    | none => 0
  have hOutBody : DetSpec
      (.seq (seqAssigns
          [(base + 2, .get (.var rEs) (.var (base + 1))),
           (base + 12, .get (.var (base + 2)) (.const 0)),
           (base + 3, .mod (.var (base + 12)) (.var rB)),
           (base + 12, .get (.var (base + 2)) (.const 1)),
           (base + 4, .mod (.var (base + 12)) (.var rB)),
           (base + 5, .emptyArr),
           (base + 6, .const 0)])
        (.seq (.while (eLt (.var (base + 6)) (.var (base + 1)))
            (.seq (seqAssigns
                [(base + 7, .get (.var rOut) (.var (base + 6))),
                 (base + 8, .get (.var (base + 7)) (.const 0)),
                 (base + 9, .get (.var (base + 8)) (.const 0)),
                 (base + 9, .mod (.var (base + 9)) (.var rB)),
                 (base + 10, .get (.var (base + 8)) (.const 1)),
                 (base + 10, .mod (.var (base + 10)) (.var rB)),
                 (base + 12, .eq (.var (base + 3)) (.var (base + 9))),
                 (base + 13, .eq (.var (base + 4)) (.var (base + 10))),
                 (base + 11, .add (.var (base + 12)) (.var (base + 13)))])
              (.seq (.ite (.var (base + 11))
                  (seqAssigns
                    [(base + 12, .get (.var (base + 7)) (.const 1)),
                     (base + 5, .push (.var (base + 5)) (.var (base + 12)))])
                  .skip)
                (.assign (base + 6) (.add (.var (base + 6)) (.const 1))))))
          (.seq (progMex (base + 5) (base + 11) (base + 12))
            (seqAssigns
              [(base + 12, .emptyArr),
               (base + 12, .push (.var (base + 12)) (.var (base + 2))),
               (base + 12, .push (.var (base + 12)) (.var (base + 11))),
               (rOut, .push (.var rOut) (.var (base + 12))),
               (base + 1, .add (.var (base + 1)) (.const 1))]))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var (base + 1)) (.var base))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 130 * (L + 2) ^ 4 * (R + 2) * (B + 2)) := by
    rintro env ⟨⟨hLB, hLEs, hLL, i, hi, hI, hO⟩, hcond⟩
    have hilt : i < L := by
      rw [(evalExpr_eLt_nat env (base + 1) base hI hLL).1] at hcond
      exact of_decide_eq_true hcond
    set eCur := es[i]'hilt
    set acc := accAt i
    have hacc_i_len : acc.length = i := hacc_len i hi
    let usedUpTo : ℕ → List ℕ := fun j =>
      (acc.take j).filterMap fun p => if binConflict B eCur p.1 then some p.2 else none
    have hused_len : ∀ j ≤ i, (usedUpTo j).length ≤ j := by
      intro j _
      have hgen : ∀ (l : List ((Fin R × Fin R) × ℕ)) (f : ((Fin R × Fin R) × ℕ) → Option ℕ),
          (l.filterMap f).length ≤ l.length := by
        intro l f; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filterMap_cons, List.length_cons]
          cases f x with
          | none => exact le_trans ih (Nat.le_succ _)
          | some _ => simp; omega
      exact le_trans (hgen _ _) (by simp)
    have hused_le_L : ∀ j ≤ i, ∀ u ∈ usedUpTo j, u ≤ L := by
      intro j _ u hu
      simp only [usedUpTo, List.mem_filterMap] at hu
      obtain ⟨p, hp, hsome⟩ := hu
      split_ifs at hsome with hcf
      injection hsome with hpeq; subst hpeq
      exact hacc_col i hi p (List.mem_of_mem_take hp)
    -- After inner loop: progMex + push [e, c] + increment i
    let AfterIn : (ℕ → Val) → Prop := fun e =>
      e rB = valOfNat B ∧ e rEs = valOfList valOfEdge es ∧ e base = valOfNat L ∧
      e (base + 1) = valOfNat i ∧ e rOut = valOfList valOfColoredEdge acc ∧
      e (base + 2) = valOfEdge eCur ∧ e (base + 5) = valOfList valOfNat (usedUpTo i)
    let AfterMex : (ℕ → Val) → Prop := fun e =>
      e rB = valOfNat B ∧ e rEs = valOfList valOfEdge es ∧ e base = valOfNat L ∧
      e (base + 1) = valOfNat i ∧ e rOut = valOfList valOfColoredEdge acc ∧
      e (base + 2) = valOfEdge eCur ∧ e (base + 11) = valOfNat (mex (usedUpTo i))
    have hMex : DetSpec (progMex (base + 5) (base + 11) (base + 12))
        AfterIn (fun _ e' => AfterMex e')
        (fun _ => 24 * ((usedUpTo i).length + 2) ^ 3 * (L + 3)) :=
      detSpec_weaken
        (progMex_spec (base + 5) (base + 11) (base + 12) (by omega) (by omega) (by omega)
          (usedUpTo i) L (hused_le_L i le_rfl))
        (fun _ h => h.2.2.2.2.2.2)
        (fun e e' h hM hfr => by
          have hfr' := frame_of_mods_Ico (progMex_mods (base + 5) (base + 11) (base + 12)) hfr
          exact ⟨by rw [hfr' rB (by omega) (by omega), h.1],
            by rw [hfr' rEs (by omega) (by omega), h.2.1],
            by rw [hfr' base (by omega) (by omega), h.2.2.1],
            by rw [hfr' (base + 1) (by omega) (by omega), h.2.2.2.1],
            by rw [hfr' rOut (by omega) (by omega), h.2.2.2.2.1],
            by rw [hfr' (base + 2) (by omega) (by omega), h.2.2.2.2.2.1], hM⟩)
        (fun _ _ => le_rfl)
    have hPush : DetSpec
        (seqAssigns
          [(base + 12, .emptyArr),
           (base + 12, .push (.var (base + 12)) (.var (base + 2))),
           (base + 12, .push (.var (base + 12)) (.var (base + 11))),
           (rOut, .push (.var rOut) (.var (base + 12))),
           (base + 1, .add (.var (base + 1)) (.const 1))])
        AfterMex (fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (fun _ => 2 * (1 + L * (2 * R + L + 13)) + 20 * (2 * R + L + 14) + 30) := by
      refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
      · rintro e e' ⟨hB1, hEs1, hL1, hI1, hO1, hE1, hM1⟩ rfl _
        set cM := mex (usedUpTo i)
        have hp1 := evalExpr_push_var (envSet e (base + 12) (.arr [])) (base + 12) (base + 2)
          (v := valOfEdge eCur) (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 12), hE1])
        rw [List.nil_append] at hp1
        have hp2 := evalExpr_push_var (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
          (base + 12) (base + 11) (v := valOfNat cM) (by rw [envSet_self])
          (by rw [envSet_ne _ (by omega : base + 11 ≠ base + 12), envSet_ne _ (by omega : base + 11 ≠ base + 12), hM1])
        rw [List.cons_append, List.nil_append] at hp2
        have hp3 := evalExpr_push_var
          (envSet (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
            (base + 12) (.arr [valOfEdge eCur, valOfNat cM]))
          rOut (base + 12) (v := valOfColoredEdge (eCur, cM))
          (by rw [envSet_ne _ (by omega : rOut ≠ base + 12), envSet_ne _ (by omega : rOut ≠ base + 12),
              envSet_ne _ (by omega : rOut ≠ base + 12), hO1, valOfList_eq_arr])
          (by simp [valOfColoredEdge, valOfPair])
        have hstepEq : acc.map valOfColoredEdge ++ [valOfColoredEdge (eCur, cM)] =
            (accAt (i + 1)).map valOfColoredEdge := by
          have hTake : acc.take i = acc := List.take_of_length_le (le_of_eq hacc_i_len)
          have husedEq : usedUpTo i = acc.filterMap (fun p => if binConflict B eCur p.1 then some p.2 else none) := by
            simp [usedUpTo, hTake]
          rw [hacc_succ i hilt]
          simp only [greedyBinColorStep, acc, eCur, cM, husedEq, List.map_append, List.map_singleton]
        rw [hstepEq, ← valOfList_eq_arr] at hp3
        have ha := evalExpr_add_one
          (envSet (envSet (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
            (base + 12) (.arr [valOfEdge eCur, valOfNat cM])) rOut (valOfList valOfColoredEdge (accAt (i + 1))))
          (base + 1)
          (by rw [envSet_ne _ (by omega : base + 1 ≠ rOut), envSet_ne _ (by omega : base + 1 ≠ base + 12),
              envSet_ne _ (by omega : base + 1 ≠ base + 12), envSet_ne _ (by omega : base + 1 ≠ base + 12), hI1])
        rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq hp1,
          evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3, evalAssigns_singleton_eq ha]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rB ≠ base + 1), envSet_ne _ hOutB.symm,
            envSet_ne _ (by omega : rB ≠ base + 12), hB1],
          by simp [envSet_ne _ (by omega : rEs ≠ base + 1), envSet_ne _ hOutEs.symm,
            envSet_ne _ (by omega : rEs ≠ base + 12), hEs1],
          by simp [envSet_ne _ (by omega : base ≠ rOut),
            hL1],
          i + 1, by omega, by simp, by simp [envSet_ne _ (by omega : rOut ≠ base + 1)]⟩, ?_⟩
        simp only [VOut, envSet_self, hI, natOfVal_valOfNat]; omega
      · rintro e ⟨_, _, _, hI1, hO1, hE1, hM1⟩
        set cM := mex (usedUpTo i)
        have hp1 := evalExpr_push_var (envSet e (base + 12) (.arr [])) (base + 12) (base + 2)
          (v := valOfEdge eCur) (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 12), hE1])
        rw [List.nil_append] at hp1
        have hp2 := evalExpr_push_var (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
          (base + 12) (base + 11) (v := valOfNat cM) (by rw [envSet_self])
          (by rw [envSet_ne _ (by omega : base + 11 ≠ base + 12), envSet_ne _ (by omega : base + 11 ≠ base + 12), hM1])
        rw [List.cons_append, List.nil_append] at hp2
        have hp3 := evalExpr_push_var
          (envSet (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
            (base + 12) (.arr [valOfEdge eCur, valOfNat cM]))
          rOut (base + 12) (v := valOfColoredEdge (eCur, cM))
          (by rw [envSet_ne _ (by omega : rOut ≠ base + 12), envSet_ne _ (by omega : rOut ≠ base + 12),
              envSet_ne _ (by omega : rOut ≠ base + 12), hO1, valOfList_eq_arr])
          (by simp [valOfColoredEdge, valOfPair])
        rw [← valOfList_eq_arr] at hp3
        have ha := evalExpr_add_one
          (envSet (envSet (envSet (envSet e (base + 12) (.arr [])) (base + 12) (.arr [valOfEdge eCur]))
            (base + 12) (.arr [valOfEdge eCur, valOfNat cM])) rOut (.arr (acc.map valOfColoredEdge ++ [valOfColoredEdge (eCur, cM)])))
          (base + 1)
          (by rw [envSet_ne _ (by omega : base + 1 ≠ rOut), envSet_ne _ (by omega : base + 1 ≠ base + 12),
              envSet_ne _ (by omega : base + 1 ≠ base + 12), envSet_ne _ (by omega : base + 1 ≠ base + 12), hI1])
        rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq hp1,
          evalAssigns_cons_eq hp2, evalAssigns_cons_eq hp3, evalAssigns_singleton_eq ha]; dsimp only
        have hblA : (valOfList valOfColoredEdge acc).bitLen ≤ 1 + L * (2 * R + L + 13) := hbl_acc i hi
        have hblE : (valOfEdge eCur).bitLen ≤ 2 * R + 7 :=
          le_trans (bitLen_valOfEdge_le eCur) (by have := nat_size_le_self' R; omega)
        have hcM_le : cM ≤ L := le_trans (mex_le_length _) (le_trans (hused_len i le_rfl) hi)
        have hblC : (valOfColoredEdge (eCur, cM)).bitLen ≤ 2 * R + L + 12 :=
          le_trans (bitLen_valOfColoredEdge_le hcM_le) (by have := nat_size_le_self' R; have := nat_size_le_self' L; omega)
        have hscM : cM.size ≤ L := le_trans (nat_size_mono' hcM_le) (nat_size_le_self' L)
        have hsi : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
        simp only [Val.bitLen_arr, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, bitLen_valOfNat]
        omega
    have hTail := detSpec_seq_chain hMex hPush
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 60 * (L + 2) ^ 4 * (R + 2) * (B + 2))
      (fun _ _ _ _ _ hp _ => hp)
      (fun _ _ _ _ => by
        set U := (L + 2) ^ 4 * (R + 2) * (B + 2)
        have hulen : (usedUpTo i).length ≤ L := le_trans (hused_len i le_rfl) hi
        have hM1 : ((usedUpTo i).length + 2) ^ 3 * (L + 3) ≤ 2 * (L + 2) ^ 4 := by
          have h1 := Nat.pow_le_pow_left (by omega : (usedUpTo i).length + 2 ≤ L + 2) 3
          have h2 : L + 3 ≤ 2 * (L + 2) := by omega
          calc ((usedUpTo i).length + 2) ^ 3 * (L + 3) ≤ (L + 2) ^ 3 * (2 * (L + 2)) := Nat.mul_le_mul h1 h2
            _ = 2 * (L + 2) ^ 4 := by ring
        have hRB : 4 ≤ (R + 2) * (B + 2) := by clear * -; ring_nf; omega
        have hM2 : 24 * ((usedUpTo i).length + 2) ^ 3 * (L + 3) ≤ 12 * U := by
          calc 24 * ((usedUpTo i).length + 2) ^ 3 * (L + 3)
              = 24 * (((usedUpTo i).length + 2) ^ 3 * (L + 3)) := by ring
            _ ≤ 24 * (2 * (L + 2) ^ 4) := Nat.mul_le_mul_left 24 hM1
            _ = 12 * ((L + 2) ^ 4 * 4) := by ring
            _ ≤ 12 * ((L + 2) ^ 4 * ((R + 2) * (B + 2))) :=
                Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ hRB)
            _ = 12 * U := by ring
        have hP2 : 1 + (2 * (1 + L * (2 * R + L + 13)) + 20 * (2 * R + L + 14) + 30) ≤ 48 * U := by
          have : 1 + (2 * (1 + L * (2 * R + L + 13)) + 20 * (2 * R + L + 14) + 30) ≤
              48 * ((L + 2) ^ 4 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
          exact this
        have h60 : 60 * (L + 2) ^ 4 * (R + 2) * (B + 2) = 60 * U := by ring
        linarith only [hM2, hP2, h60])
    have hMid := detSpec_seq
      (progGreedyBinColor_inner rB rEs rOut base hB hEs hOut B es i hilt)
      hTail
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 1 + (i * (52 * (L + 2) ^ 2 * (R + 2) * (B + 2)) + (5 * L + 17)) +
        60 * (L + 2) ^ 4 * (R + 2) * (B + 2))
      (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
    set initList : List (ℕ × Expr) :=
      [(base + 2, .get (.var rEs) (.var (base + 1))),
       (base + 12, .get (.var (base + 2)) (.const 0)),
       (base + 3, .mod (.var (base + 12)) (.var rB)),
       (base + 12, .get (.var (base + 2)) (.const 1)),
       (base + 4, .mod (.var (base + 12)) (.var rB)),
       (base + 5, .emptyArr),
       (base + 6, .const 0)]
    have hFull := detSpec_seq (detSpec_seqAssigns initList (fun e => e = env)) hMid
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 130 * (L + 2) ^ 4 * (R + 2) * (B + 2))
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg1 := evalExpr_get e rEs (base + 1) (by rw [hLEs, valOfList_eq_arr]) hI
        have hilt' : i < es.length := hilt
        have hgetD1 : (es.map valOfEdge).getD i (.int 0) = valOfEdge eCur := by
          simp [List.getD, hilt', eCur]
        rw [hgetD1, ← valOfList_eq_arr] at hg1
        set u1 := envSet e (base + 2) (valOfEdge eCur)
        have hg2 := evalExpr_get_zero' u1 (base + 2) (by dsimp only [u1]; rw [envSet_self]; rfl)
        have hgetD2 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 0 (.int 0) = valOfNat eCur.1.1 := rfl
        rw [hgetD2] at hg2
        set u2 := envSet u1 (base + 12) (valOfNat eCur.1.1)
        have hm1 := evalExpr_mod_nat u2 (base + 12) rB
          (by dsimp only [u2]; rw [envSet_self])
          (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 2), hLB])
        set u3 := envSet u2 (base + 3) (valOfNat (eCur.1.1 % B))
        have hg3 := evalExpr_get_one' u3 (base + 2)
          (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : base + 2 ≠ base + 3),
              envSet_ne _ (by omega : base + 2 ≠ base + 12), envSet_self]; rfl)
        have hgetD3 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 1 (.int 0) = valOfNat eCur.2.1 := rfl
        rw [hgetD3] at hg3
        set u4 := envSet u3 (base + 12) (valOfNat eCur.2.1)
        have hm2 := evalExpr_mod_nat u4 (base + 12) rB
          (by dsimp only [u4]; rw [envSet_self])
          (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 2), hLB])
        set u5 := envSet u4 (base + 4) (valOfNat (eCur.2.1 % B))
        simp only [initList]
        rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hm1,
          evalAssigns_cons_eq hg3, evalAssigns_cons_eq hm2,
          evalAssigns_cons_eq (evalExpr_emptyArr u5),
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        dsimp only [u5, u4, u3, u2, u1]
        exact ⟨by simp [envSet_ne _ (by omega : rB ≠ base + 6), envSet_ne _ (by omega : rB ≠ base + 5),
            envSet_ne _ (by omega : rB ≠ base + 4), envSet_ne _ (by omega : rB ≠ base + 12),
            envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ (by omega : rB ≠ base + 2), hLB],
          by simp [envSet_ne _ (by omega : rEs ≠ base + 6), envSet_ne _ (by omega : rEs ≠ base + 5),
            envSet_ne _ (by omega : rEs ≠ base + 4), envSet_ne _ (by omega : rEs ≠ base + 12),
            envSet_ne _ (by omega : rEs ≠ base + 3), envSet_ne _ (by omega : rEs ≠ base + 2), hLEs],
          by simp [hLL, L],
          by simp [hI],
          by simp [envSet_ne _ (by omega : rOut ≠ base + 6), envSet_ne _ (by omega : rOut ≠ base + 5),
            envSet_ne _ (by omega : rOut ≠ base + 4), envSet_ne _ (by omega : rOut ≠ base + 12),
            envSet_ne _ (by omega : rOut ≠ base + 3), envSet_ne _ (by omega : rOut ≠ base + 2), hO, acc, accAt],
          by simp [eCur],
          by simp [eCur],
          by simp [eCur],
          by simp,
          by simp [valOfList]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ hEq rfl _
        subst hEq
        have hg1 := evalExpr_get e rEs (base + 1) (by rw [hLEs, valOfList_eq_arr]) hI
        have hilt' : i < es.length := hilt
        have hgetD1 : (es.map valOfEdge).getD i (.int 0) = valOfEdge eCur := by
          simp [List.getD, hilt', eCur]
        rw [hgetD1, ← valOfList_eq_arr] at hg1
        set u1 := envSet e (base + 2) (valOfEdge eCur)
        have hg2 := evalExpr_get_zero' u1 (base + 2) (by dsimp only [u1]; rw [envSet_self]; rfl)
        have hgetD2 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 0 (.int 0) = valOfNat eCur.1.1 := rfl
        rw [hgetD2] at hg2
        set u2 := envSet u1 (base + 12) (valOfNat eCur.1.1)
        have hm1 := evalExpr_mod_nat u2 (base + 12) rB
          (by dsimp only [u2]; rw [envSet_self])
          (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 2), hLB])
        set u3 := envSet u2 (base + 3) (valOfNat (eCur.1.1 % B))
        have hg3 := evalExpr_get_one' u3 (base + 2)
          (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : base + 2 ≠ base + 3),
              envSet_ne _ (by omega : base + 2 ≠ base + 12), envSet_self]; rfl)
        have hgetD3 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 1 (.int 0) = valOfNat eCur.2.1 := rfl
        rw [hgetD3] at hg3
        set u4 := envSet u3 (base + 12) (valOfNat eCur.2.1)
        have hm2 := evalExpr_mod_nat u4 (base + 12) rB
          (by dsimp only [u4]; rw [envSet_self])
          (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ (by omega : rB ≠ base + 12),
              envSet_ne _ (by omega : rB ≠ base + 2), hLB])
        set u5 := envSet u4 (base + 4) (valOfNat (eCur.2.1 % B))
        simp only [initList]
        rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hm1,
          evalAssigns_cons_eq hg3, evalAssigns_cons_eq hm2,
          evalAssigns_cons_eq (evalExpr_emptyArr u5),
          evalAssigns_singleton_eq (evalExpr_const_zero _)]
        simp only [bitLen_valOfNat]
        set U := (L + 2) ^ 4 * (R + 2) * (B + 2)
        have hblE : (Val.arr [valOfNat eCur.1.1, valOfNat eCur.2.1]).bitLen ≤ 2 * R + 7 := by
          have := bitLen_valOfEdge_le eCur; have hsR := nat_size_le_self' R
          simpa [valOfEdge, valOfPair] using le_trans this (by omega)
        have hsi : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
        have hsB : B.size ≤ B := nat_size_le_self' B
        have hs1 : eCur.1.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt eCur.1.2)) (nat_size_le_self' R)
        have hs2 : eCur.2.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt eCur.2.2)) (nat_size_le_self' R)
        have h0 : (0 : ℕ).size = 0 := by decide
        have h1 : (1 : ℕ).size = 1 := by decide
        rw [h0, h1]
        have hMul1 : (eCur.1.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hMul2 : (eCur.2.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hLoopBd : i * (52 * (L + 2) ^ 2 * (R + 2) * (B + 2)) ≤ 52 * U := by
          have hi2 : i ≤ (L + 2) ^ 2 := by clear * - hi; nlinarith only [hi]
          calc i * (52 * (L + 2) ^ 2 * (R + 2) * (B + 2))
              ≤ (L + 2) ^ 2 * (52 * (L + 2) ^ 2 * (R + 2) * (B + 2)) := Nat.mul_le_mul_right _ hi2
            _ = 52 * U := by ring
        have hRem : 1 + (6 + (2 * (1 + L * (2 * R + 8)) + 2 * (L + 2)) + (2 * (2 * R + 7) + 4) +
            ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (2 * (2 * R + 7) + 6) +
            ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + 1 + 2) + (1 + (5 * L + 17)) ≤ 18 * U := by
          have : 1 + (6 + (2 * (1 + L * (2 * R + 8)) + 2 * (L + 2)) + (2 * (2 * R + 7) + 4) +
              ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (2 * (2 * R + 7) + 6) +
              ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + 1 + 2) + (1 + (5 * L + 17)) ≤
              18 * ((L + 2) ^ 4 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
          exact this
        have h60 : 60 * (L + 2) ^ 4 * (R + 2) * (B + 2) = 60 * U := by ring
        have h130 : 130 * (L + 2) ^ 4 * (R + 2) * (B + 2) = 130 * U := by ring
        linarith only [hbl_es, hblE, hsi, hsB, hs1, hs2, hMul1, hMul2, hLoopBd, hRem, h60, h130])
    exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (eLt (.var (base + 1)) (.var base)) _ InvOut VOut
    (fun _ => 130 * (L + 2) ^ 4 * (R + 2) * (B + 2))
    (132 * (L + 2) ^ 4 * (R + 2) * (B + 2))
    (5 * L + 17)
    hOutBody
    (by
      rintro env ⟨_, _, hLL, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hI hLL hi
      have hsL := nat_size_le_self' L
      have hG : 5 * L + 17 ≤ 2 * ((L + 2) ^ 4 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
      have h130 : 130 * (L + 2) ^ 4 * (R + 2) * (B + 2) = 130 * ((L + 2) ^ 4 * (R + 2) * (B + 2)) := by ring
      have h132 : 132 * (L + 2) ^ 4 * (R + 2) * (B + 2) = 132 * ((L + 2) ^ 4 * (R + 2) * (B + 2)) := by ring
      omega)
    (by
      rintro env ⟨_, _, hLL, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hI hLL hi
      have hsL := nat_size_le_self' L; omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rOut, .emptyArr), (base, .len (.var rEs)), (base + 1, .const 0)] _)
    hOutLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLB, hLEs⟩ rfl _
    have hlen := evalExpr_len (envSet env rOut (.arr [])) rEs
      (by rw [envSet_ne _ hOutEs.symm, hLEs, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq hlen,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rB ≠ base + 1), envSet_ne _ (by omega : rB ≠ base),
        envSet_ne _ hOutB.symm, hLB],
      by simp [envSet_ne _ (by omega : rEs ≠ base + 1), envSet_ne _ (by omega : rEs ≠ base),
        envSet_ne _ hOutEs.symm, hLEs],
      by simp [L],
      0, Nat.zero_le L, by simp,
      by simp [envSet_ne _ (by omega : rOut ≠ base + 1), envSet_ne _ (by omega : rOut ≠ base),
        accAt, valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, _, hLL, i, hi, hI, hO⟩, hcnd⟩ _ _
    have hnlt : ¬ i < L := by
      rw [(evalExpr_eLt_nat env₂ (base + 1) base hI hLL).1] at hcnd
      exact of_decide_eq_false hcnd
    have hiL : i = L := by omega
    subst hiL; rw [hO, hacc_full]
  · rintro env env₁ ⟨_, hLEs⟩ rfl _
    have hlen := evalExpr_len (envSet env rOut (.arr [])) rEs
      (by rw [envSet_ne _ hOutEs.symm, hLEs, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq hlen,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [VOut, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    set U := (L + 2) ^ 5 * (R + 2) * (B + 2)
    have hLoopBd : L * (132 * (L + 2) ^ 4 * (R + 2) * (B + 2)) ≤ 132 * U := by
      calc L * (132 * (L + 2) ^ 4 * (R + 2) * (B + 2))
          ≤ (L + 2) * (132 * (L + 2) ^ 4 * (R + 2) * (B + 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = 132 * U := by ring
    have hRem : 1 + (2 + 1 + 2 * (1 + L * (2 * R + 8)) + 2) + (5 * L + 17) ≤ 18 * U := by
      have : 1 + (2 + 1 + 2 * (1 + L * (2 * R + 8)) + 2) + (5 * L + 17) ≤
          18 * ((L + 2) ^ 5 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
      exact this
    have h150 : 150 * (L + 2) ^ 5 * (R + 2) * (B + 2) = 150 * U := by ring
    linarith only [hbl_es, hLoopBd, hRem, h150]

/-- Filter `colored` for entries with colour `== c`, storing their edges in `rSub`.
Modifies `rSub` and `base .. base + 4`. -/
def progChunkFilter (rColored rC rSub base : ℕ) : DetProg :=
  .seq (seqAssigns [(rSub, .emptyArr), (base, .len (.var rColored)), (base + 1, .const 0)])
    (.while (eLt (.var (base + 1)) (.var base))
      (.seq (seqAssigns
          [(base + 2, .get (.var rColored) (.var (base + 1))),
           (base + 3, .get (.var (base + 2)) (.const 1))])
        (.seq (.ite (.eq (.var (base + 3)) (.var rC))
            (seqAssigns
              [(base + 4, .get (.var (base + 2)) (.const 0)),
               (rSub, .push (.var rSub) (.var (base + 4)))])
            .skip)
          (.assign (base + 1) (.add (.var (base + 1)) (.const 1))))))

lemma progChunkFilter_mods (rColored rC rSub base : ℕ) :
    (progChunkFilter rColored rC rSub base).mods ⊆ insert rSub (Finset.Ico base (base + 5)) := by
  intro r hr
  simp only [progChunkFilter, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty, or_false] at hr ⊢
  omega

theorem progChunkFilter_spec (rColored rC rSub base : ℕ)
    (hCol : rColored < base) (hC : rC < base) (hSub : rSub < base)
    (hSubCol : rSub ≠ rColored) (hSubC : rSub ≠ rC)
    {R : ℕ} (colored : List ((Fin R × Fin R) × ℕ)) (c U : ℕ)
    (hU : ∀ p ∈ colored, p.2 ≤ U) (hcU : c ≤ U) :
    DetSpec (progChunkFilter rColored rC rSub base)
      (fun env => env rColored = valOfList valOfColoredEdge colored ∧ env rC = valOfNat c)
      (fun _ env' =>
        env' rSub = valOfList valOfEdge ((colored.filter fun p => p.2 == c).map Prod.fst))
      (fun _ => 40 * (colored.length + 2) ^ 2 * (R + 2) * (U + 3)) := by
  set L := colored.length
  let subAt : ℕ → List (Fin R × Fin R) := fun i =>
    ((colored.take i).filter fun p => p.2 == c).map Prod.fst
  have hbl_col : (valOfList valOfColoredEdge colored).bitLen ≤ 1 + L * (2 * R + U + 13) := by
    have h1 := bitLen_valOfList_le (enc := valOfColoredEdge) (xs := colored) (B := 2 * R + U + 12)
      (fun p hp => le_trans (bitLen_valOfColoredEdge_le (hU p hp))
        (by have := nat_size_le_self' R; have := nat_size_le_self' U; omega))
    simpa only [show 1 + (2 * R + U + 12) = 2 * R + U + 13 by omega] using h1
  have hbl_sub : ∀ i ≤ L, (valOfList valOfEdge (subAt i)).bitLen ≤ 1 + L * (2 * R + 8) := by
    intro i _
    have h1 := bitLen_valOfList_le (enc := valOfEdge) (xs := subAt i) (B := 2 * R + 7)
      (fun e _ => le_trans (bitLen_valOfEdge_le e) (by have := nat_size_le_self' R; omega))
    have hlen : (subAt i).length ≤ L := by
      simp only [subAt, List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp [L])
    have h2 : (subAt i).length * (1 + (2 * R + 7)) ≤ L * (2 * R + 8) := Nat.mul_le_mul hlen (by omega)
    omega
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rColored = valOfList valOfColoredEdge colored ∧ env rC = valOfNat c ∧ env base = valOfNat L ∧
    ∃ i ≤ L, env (base + 1) = valOfNat i ∧ env rSub = valOfList valOfEdge (subAt i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 1)) with
    | some i => L - i
    | none => 0
  have hBody : DetSpec
      (.seq (seqAssigns
          [(base + 2, .get (.var rColored) (.var (base + 1))),
           (base + 3, .get (.var (base + 2)) (.const 1))])
        (.seq (.ite (.eq (.var (base + 3)) (.var rC))
            (seqAssigns
              [(base + 4, .get (.var (base + 2)) (.const 0)),
               (rSub, .push (.var rSub) (.var (base + 4)))])
            .skip)
          (.assign (base + 1) (.add (.var (base + 1)) (.const 1)))))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var (base + 1)) (.var base))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 30 * (L + 2) * (R + 2) * (U + 3)) := by
    intro env ⟨⟨hLCol, hLC, hLL, i, hi, hI, hS⟩, hcond⟩
    have hilt : i < L := by
      rw [(evalExpr_eLt_nat env (base + 1) base hI hLL).1] at hcond
      exact of_decide_eq_true hcond
    have hilt' : i < colored.length := hilt
    set pi := colored[i]'hilt'
    have hpi_col : pi.2 ≤ U := hU pi (List.getElem_mem hilt')
    have hsub_succ : subAt (i + 1) = if pi.2 = c then subAt i ++ [pi.1] else subAt i := by
      simp only [subAt, List.take_succ_eq_append_getElem hilt', List.filter_append, List.filter_cons,
        List.filter_nil, List.map_append, pi]
      by_cases hpc : (colored[i]'hilt').2 = c <;> simp [hpc]
    let M1 : (ℕ → Val) → Prop := fun e =>
      e rColored = valOfList valOfColoredEdge colored ∧ e rC = valOfNat c ∧ e base = valOfNat L ∧
      e (base + 1) = valOfNat i ∧ e rSub = valOfList valOfEdge (subAt i) ∧
      e (base + 2) = valOfColoredEdge pi ∧ e (base + 3) = valOfNat pi.2
    let M2 : (ℕ → Val) → Prop := fun e =>
      e rColored = valOfList valOfColoredEdge colored ∧ e rC = valOfNat c ∧ e base = valOfNat L ∧
      e (base + 1) = valOfNat i ∧ e rSub = valOfList valOfEdge (subAt (i + 1))
    have hGet : DetSpec
        (seqAssigns [(base + 2, .get (.var rColored) (.var (base + 1))),
                     (base + 3, .get (.var (base + 2)) (.const 1))])
        (fun e => e = env) (fun _ e₁ => M1 e₁)
        (fun _ => 1 + (2 * (1 + L * (2 * R + U + 13)) + 2 * (L + 2)) + (2 * (2 * R + U + 12) + 6)) := by
      refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
      · rintro e e₁ hEq rfl _; subst hEq
        have hg1 := evalExpr_get e rColored (base + 1) (by rw [hLCol, valOfList_eq_arr]) hI
        have hgetD1 : (colored.map valOfColoredEdge).getD i (.int 0) = valOfColoredEdge pi := by
          simp [List.getD, hilt', pi]
        rw [hgetD1, ← valOfList_eq_arr] at hg1
        have hg2 := evalExpr_get_one' (envSet e (base + 2) (valOfColoredEdge pi)) (base + 2)
          (by rw [envSet_self]; rfl)
        have hgetD2 : ([valOfEdge pi.1, valOfNat pi.2]).getD 1 (.int 0) = valOfNat pi.2 := rfl
        rw [hgetD2] at hg2
        rw [evalAssigns_cons_eq hg1, evalAssigns_singleton_eq hg2]
        exact ⟨by simp [envSet_ne _ (by omega : rColored ≠ base + 3), envSet_ne _ (by omega : rColored ≠ base + 2), hLCol],
          by simp [envSet_ne _ (by omega : rC ≠ base + 3), envSet_ne _ (by omega : rC ≠ base + 2), hLC],
          by simp [hLL],
          by simp [hI],
          by simp [envSet_ne _ (by omega : rSub ≠ base + 3), envSet_ne _ (by omega : rSub ≠ base + 2), hS],
          by simp, by simp⟩
      · rintro e hEq; subst hEq
        have hg1 := evalExpr_get e rColored (base + 1) (by rw [hLCol, valOfList_eq_arr]) hI
        have hgetD1 : (colored.map valOfColoredEdge).getD i (.int 0) = valOfColoredEdge pi := by
          simp [List.getD, hilt', pi]
        rw [hgetD1, ← valOfList_eq_arr] at hg1
        have hg2 := evalExpr_get_one' (envSet e (base + 2) (valOfColoredEdge pi)) (base + 2)
          (by rw [envSet_self]; rfl)
        rw [evalAssigns_cons_eq hg1, evalAssigns_singleton_eq hg2]; dsimp only
        have hblP : (Val.arr [valOfEdge pi.1, valOfNat pi.2]).bitLen ≤ 2 * R + U + 12 := by
          have := bitLen_valOfColoredEdge_le hpi_col
          have hsR := nat_size_le_self' R; have hsU := nat_size_le_self' U
          simpa [valOfColoredEdge, valOfPair] using le_trans this (by omega)
        have hsi : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
        have h1 : (1 : ℕ).size = 1 := by decide
        simp only [bitLen_valOfNat]; rw [h1]; omega
    have hIte : DetSpec
        (.ite (.eq (.var (base + 3)) (.var rC))
          (seqAssigns [(base + 4, .get (.var (base + 2)) (.const 0)),
                       (rSub, .push (.var rSub) (.var (base + 4)))])
          .skip)
        M1 (fun _ e₂ => M2 e₂)
        (fun _ => 1 + (2 * (2 * R + U + 12) + 4) + (2 * (1 + L * (2 * R + 8)) + 2 * (2 * R + 7)) + 4 * (U + 2) + 4) := by
      refine detSpec_ite_const
        (Bt := 1 + (2 * (2 * R + U + 12) + 4) + (2 * (1 + L * (2 * R + 8)) + 2 * (2 * R + 7))) (Bf := 1)
        (detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) (by
          rintro e e₂ ⟨⟨hCol1, hC1, hL1, hI1, hS1, hP1, hPc1⟩, hcnd⟩ rfl _
          have hpc : pi.2 = c := by
            rw [evalExpr_eq_nat_val e (base + 3) rC hPc1 hC1] at hcnd
            by_contra hne; simp [hne, valOfNat] at hcnd
          have hg := evalExpr_get_zero' e (base + 2) (by rw [hP1]; rfl)
          have hgetD : ([valOfEdge pi.1, valOfNat pi.2]).getD 0 (.int 0) = valOfEdge pi.1 := rfl
          rw [hgetD] at hg
          have hp := evalExpr_push_var (envSet e (base + 4) (valOfEdge pi.1)) rSub (base + 4)
            (v := valOfEdge pi.1)
            (by rw [envSet_ne _ (by omega : rSub ≠ base + 4), hS1, valOfList_eq_arr])
            (by simp)
          rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]
          exact ⟨by simp [envSet_ne _ hSubCol.symm, envSet_ne _ (by omega : rColored ≠ base + 4), hCol1],
            by simp [envSet_ne _ hSubC.symm, envSet_ne _ (by omega : rC ≠ base + 4), hC1],
            by simp [envSet_ne _ (by omega : base ≠ rSub), hL1],
            by simp [envSet_ne _ (by omega : base + 1 ≠ rSub), hI1],
            by simp only [envSet_self]; rw [hsub_succ, if_pos hpc, valOfList_eq_arr, List.map_append, List.map_singleton]⟩)
          (by
            rintro e ⟨⟨_, _, _, _, hS1, hP1, _⟩, _⟩
            have hg := evalExpr_get_zero' e (base + 2) (by rw [hP1]; rfl)
            have hgetD : ([valOfEdge pi.1, valOfNat pi.2]).getD 0 (.int 0) = valOfEdge pi.1 := rfl
            rw [hgetD] at hg
            have hp := evalExpr_push_var (envSet e (base + 4) (valOfEdge pi.1)) rSub (base + 4)
              (v := valOfEdge pi.1)
              (by rw [envSet_ne _ (by omega : rSub ≠ base + 4), hS1, valOfList_eq_arr])
              (by simp)
            rw [← valOfList_eq_arr] at hp
            rw [evalAssigns_cons_eq hg, evalAssigns_singleton_eq hp]; dsimp only
            have hblP : (Val.arr [valOfEdge pi.1, valOfNat pi.2]).bitLen ≤ 2 * R + U + 12 := by
              have := bitLen_valOfColoredEdge_le hpi_col
              have hsR := nat_size_le_self' R; have hsU := nat_size_le_self' U
              simpa [valOfColoredEdge, valOfPair] using le_trans this (by omega)
            have hblS := hbl_sub i hi
            have hblE : (valOfEdge pi.1).bitLen ≤ 2 * R + 7 :=
              le_trans (bitLen_valOfEdge_le pi.1) (by have := nat_size_le_self' R; omega)
            have h0 : (0 : ℕ).size = 0 := by decide
            simp only [bitLen_valOfNat]; rw [h0]; omega))
        (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
          rintro e e₂ ⟨⟨hCol1, hC1, hL1, hI1, hS1, _, hPc1⟩, hcnd⟩ hEq _
          subst e₂
          have hpc : pi.2 ≠ c := by
            rw [evalExpr_eq_nat_val e (base + 3) rC hPc1 hC1] at hcnd
            intro heq; simp [heq, valOfNat] at hcnd
          exact ⟨hCol1, hC1, hL1, hI1, by rw [hsub_succ, if_neg hpc]; exact hS1⟩)
          (fun _ _ => le_rfl))
        (by
          rintro e ⟨_, hC1, _, _, _, _, hPc1⟩
          rw [evalExpr_eq_nat_val e (base + 3) rC hPc1 hC1]; dsimp only
          simp only [bitLen_valOfNat]
          have hs1 : pi.2.size ≤ U := le_trans (nat_size_mono' hpi_col) (nat_size_le_self' U)
          have hs2 : c.size ≤ U := le_trans (nat_size_mono' hcU) (nat_size_le_self' U)
          have hmax : max (1 + (2 * (2 * R + U + 12) + 4) + (2 * (1 + L * (2 * R + 8)) + 2 * (2 * R + 7))) 1 =
              1 + (2 * (2 * R + U + 12) + 4) + (2 * (1 + L * (2 * R + 8)) + 2 * (2 * R + 7)) :=
            Nat.max_eq_left (by omega)
          rw [hmax]; omega)
    have hInc : DetSpec (.assign (base + 1) (.add (.var (base + 1)) (.const 1)))
        M2 (fun _ e' => Inv e' ∧ V e' < V env) (fun _ => 2 * (L + 2) + 6) := by
      refine detSpec_weaken (detSpec_assign (base + 1) (.add (.var (base + 1)) (.const 1)) M2)
        (fun _ h => h) ?_ ?_
      · rintro e e' ⟨hCol1, hC1, hL1, hI1, hS1⟩ rfl _
        rw [evalExpr_add_one e (base + 1) hI1]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rColored ≠ base + 1), hCol1],
          by simp [envSet_ne _ (by omega : rC ≠ base + 1), hC1],
          by simp [hL1],
          i + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rSub ≠ base + 1), hS1]⟩, ?_⟩
        simp only [V, envSet_self, hI, natOfVal_valOfNat]; omega
      · rintro e ⟨_, _, _, hI1, _⟩
        rw [evalExpr_add_one e (base + 1) hI1]; simp only [bitLen_valOfNat]
        have : i.size ≤ L := le_trans (nat_size_mono' hi) (nat_size_le_self' L)
        omega
    have h23 := detSpec_seq_chain hIte hInc
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 15 * (L + 2) * (R + 2) * (U + 3))
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by clear * -; ring_nf; omega)
    have h123 := detSpec_seq_chain hGet h23
      (Post := fun _ e' => Inv e' ∧ V e' < V env)
      (B := fun _ => 30 * (L + 2) * (R + 2) * (U + 3))
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by clear * -; ring_nf; omega)
    exact h123 env rfl
  have hLoop := detSpec_while_uniform (eLt (.var (base + 1)) (.var base)) _ Inv V
    (fun _ => 30 * (L + 2) * (R + 2) * (U + 3))
    (32 * (L + 2) * (R + 2) * (U + 3))
    (5 * L + 17)
    hBody
    (by
      rintro env ⟨_, _, hLL, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hI hLL hi
      have hsL := nat_size_le_self' L
      have hG : 5 * L + 17 ≤ 2 * ((L + 2) * (R + 2) * (U + 3)) := by clear * -; ring_nf; omega
      have h30 : 30 * (L + 2) * (R + 2) * (U + 3) = 30 * ((L + 2) * (R + 2) * (U + 3)) := by ring
      have h32 : 32 * (L + 2) * (R + 2) * (U + 3) = 32 * ((L + 2) * (R + 2) * (U + 3)) := by ring
      omega)
    (by
      rintro env ⟨_, _, hLL, i, hi, hI, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 1) base hI hLL hi
      have hsL := nat_size_le_self' L; omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rSub, .emptyArr), (base, .len (.var rColored)), (base + 1, .const 0)] _)
    hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLCol, hLC⟩ rfl _
    have hlen := evalExpr_len (envSet env rSub (.arr [])) rColored
      (by rw [envSet_ne _ hSubCol.symm, hLCol, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq hlen,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rColored ≠ base + 1), envSet_ne _ (by omega : rColored ≠ base),
        envSet_ne _ hSubCol.symm, hLCol],
      by simp [envSet_ne _ (by omega : rC ≠ base + 1), envSet_ne _ (by omega : rC ≠ base),
        envSet_ne _ hSubC.symm, hLC],
      by simp [L],
      0, Nat.zero_le L, by simp,
      by simp [envSet_ne _ (by omega : rSub ≠ base + 1), envSet_ne _ (by omega : rSub ≠ base),
        subAt, valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, _, hLL, i, hi, hI, hS⟩, hcnd⟩ _ _
    have hnlt : ¬ i < L := by
      rw [(evalExpr_eLt_nat env₂ (base + 1) base hI hLL).1] at hcnd
      exact of_decide_eq_false hcnd
    have hiL : i = L := by omega
    subst hiL; simpa [subAt, L] using hS
  · rintro env env₁ ⟨hLCol, _⟩ rfl _
    have hlen := evalExpr_len (envSet env rSub (.arr [])) rColored
      (by rw [envSet_ne _ hSubCol.symm, hLCol, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq hlen,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    set W := (L + 2) ^ 2 * (R + 2) * (U + 3)
    have hLoopBd : L * (32 * (L + 2) * (R + 2) * (U + 3)) ≤ 32 * W := by
      calc L * (32 * (L + 2) * (R + 2) * (U + 3))
          ≤ (L + 2) * (32 * (L + 2) * (R + 2) * (U + 3)) := Nat.mul_le_mul_right _ (by omega)
        _ = 32 * W := by ring
    have hRem : 1 + (2 + 1 + 2 * (1 + L * (2 * R + U + 13)) + 2) + (5 * L + 17) ≤ 8 * W := by
      have : 1 + (2 + 1 + 2 * (1 + L * (2 * R + U + 13)) + 2) + (5 * L + 17) ≤
          8 * ((L + 2) ^ 2 * (R + 2) * (U + 3)) := by clear * -; ring_nf; omega
      exact this
    have h40 : 40 * (L + 2) ^ 2 * (R + 2) * (U + 3) = 40 * W := by ring
    linarith only [hbl_col, hLoopBd, hRem, h40]

/-- Chunk `rSub` into `len(rSub) / h` blocks of exact length `h`, appending each to `rBlks`
whenever `len(rBlks) < M`. Modifies `rBlks` and `base .. base + 7`. -/
def progChunkEmit (rM rH rSub rBlks base : ℕ) : DetProg :=
  .seq (seqAssigns
      [(base, .len (.var rSub)),
       (base + 1, .div (.var base) (.var rH)),
       (base + 2, .const 0)])
    (.while (eLt (.var (base + 2)) (.var (base + 1)))
      (.seq (seqAssigns
          [(base + 3, .emptyArr),
           (base + 4, .const 0),
           (base + 5, .mul (.var (base + 2)) (.var rH))])
        (.seq (.while (eLt (.var (base + 4)) (.var rH))
            (seqAssigns
              [(base + 6, .add (.var (base + 5)) (.var (base + 4))),
               (base + 7, .get (.var rSub) (.var (base + 6))),
               (base + 3, .push (.var (base + 3)) (.var (base + 7))),
               (base + 4, .add (.var (base + 4)) (.const 1))]))
          (.seq (.assign (base + 6) (.len (.var rBlks)))
            (.seq (.ite (eLt (.var (base + 6)) (.var rM))
                (.assign rBlks (.push (.var rBlks) (.var (base + 3))))
                .skip)
              (.assign (base + 2) (.add (.var (base + 2)) (.const 1))))))))

lemma progChunkEmit_mods (rM rH rSub rBlks base : ℕ) :
    (progChunkEmit rM rH rSub rBlks base).mods ⊆ insert rBlks (Finset.Ico base (base + 8)) := by
  intro r hr
  simp only [progChunkEmit, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico, Finset.notMem_empty, or_false] at hr ⊢
  omega

theorem progChunkEmit_spec (rM rH rSub rBlks base : ℕ)
    (hM : rM < base) (hH : rH < base) (hSub : rSub < base) (hBlks : rBlks < base)
    (hBlksM : rBlks ≠ rM) (hBlksH : rBlks ≠ rH) (hBlksSub : rBlks ≠ rSub)
    {R : ℕ} (M h : ℕ) (hh : 0 < h) (sub : List (Fin R × Fin R))
    (accBlks : List (List (Fin R × Fin R))) (hAccLen : ∀ blk ∈ accBlks, blk.length = h) :
    DetSpec (progChunkEmit rM rH rSub rBlks base)
      (fun env =>
        env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rSub = valOfList valOfEdge sub ∧
        env rBlks = valOfList (valOfList valOfEdge) (accBlks.take M))
      (fun _ env' =>
        env' rBlks = valOfList (valOfList valOfEdge) ((accBlks ++ chunkFull h sub).take M))
      (fun _ => 80 * (sub.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by
  set L := sub.length
  set Q := L / h
  have hQ_le : Q ≤ L := Nat.div_le_self L h
  let blksAt : ℕ → List (List (Fin R × Fin R)) := fun b =>
    accBlks ++ (List.range b).map fun t => (sub.drop (t * h)).take h
  have hblks_full : blksAt Q = accBlks ++ chunkFull h sub := by
    simp [blksAt, chunkFull, hh.ne', Q, L]
  have hblks_succ : ∀ b, blksAt (b + 1) = blksAt b ++ [(sub.drop (b * h)).take h] := fun b => by
    simp [blksAt, List.range_succ, List.append_assoc]
  have hblks_len : ∀ b ≤ Q, ∀ blk ∈ blksAt b, blk.length = h := by
    intro b hb blk hblk
    simp only [blksAt, List.mem_append, List.mem_map, List.mem_range] at hblk
    rcases hblk with h1 | ⟨t, ht, rfl⟩
    · exact hAccLen blk h1
    · have h1 : (t + 1) * h ≤ L :=
        le_trans (Nat.mul_le_mul_right h (by omega : t + 1 ≤ Q)) (Nat.div_mul_le_self L h)
      have h2 : t * h + h ≤ L := by linarith only [h1, show (t + 1) * h = t * h + h by ring]
      simp only [List.length_take, List.length_drop]; omega
  have hbl_sub : (valOfList valOfEdge sub).bitLen ≤ 1 + L * (2 * R + 8) := by
    have h1 := bitLen_valOfList_le (enc := valOfEdge) (xs := sub) (B := 2 * R + 7)
      (fun e _ => le_trans (bitLen_valOfEdge_le e) (by have := nat_size_le_self' R; omega))
    simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h1
  have hbl_blk : ∀ (blk : List (Fin R × Fin R)), blk.length ≤ h →
      (valOfList valOfEdge blk).bitLen ≤ 1 + h * (2 * R + 8) := by
    intro blk hlen
    have h1 := bitLen_valOfList_le (enc := valOfEdge) (xs := blk) (B := 2 * R + 7)
      (fun e _ => le_trans (bitLen_valOfEdge_le e) (by have := nat_size_le_self' R; omega))
    have h2 : blk.length * (1 + (2 * R + 7)) ≤ h * (2 * R + 8) := Nat.mul_le_mul hlen (by omega)
    omega
  have hbl_blks : ∀ b ≤ Q,
      (valOfList (valOfList valOfEdge) ((blksAt b).take M)).bitLen ≤
        1 + M * (2 + h * (2 * R + 8)) := by
    intro b hb
    have h1 := bitLen_valOfList_le (enc := valOfList valOfEdge) (xs := (blksAt b).take M)
      (B := 1 + h * (2 * R + 8)) (fun blk hblk =>
        hbl_blk blk (le_of_eq (hblks_len b hb blk (List.mem_of_mem_take hblk))))
    have hlen : ((blksAt b).take M).length ≤ M := by simp
    have h2 : ((blksAt b).take M).length * (1 + (1 + h * (2 * R + 8))) ≤ M * (2 + h * (2 * R + 8)) :=
      Nat.mul_le_mul hlen (by omega)
    omega
  set InvOut : (ℕ → Val) → Prop := fun env =>
    env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rSub = valOfList valOfEdge sub ∧
    env (base + 1) = valOfNat Q ∧
    ∃ b ≤ Q, env (base + 2) = valOfNat b ∧
      env rBlks = valOfList (valOfList valOfEdge) ((blksAt b).take M)
  set VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 2)) with
    | some b => Q - b
    | none => 0
  have hOutBody : DetSpec
      (.seq (seqAssigns
          [(base + 3, .emptyArr),
           (base + 4, .const 0),
           (base + 5, .mul (.var (base + 2)) (.var rH))])
        (.seq (.while (eLt (.var (base + 4)) (.var rH))
            (seqAssigns
              [(base + 6, .add (.var (base + 5)) (.var (base + 4))),
               (base + 7, .get (.var rSub) (.var (base + 6))),
               (base + 3, .push (.var (base + 3)) (.var (base + 7))),
               (base + 4, .add (.var (base + 4)) (.const 1))]))
          (.seq (.assign (base + 6) (.len (.var rBlks)))
            (.seq (.ite (eLt (.var (base + 6)) (.var rM))
                (.assign rBlks (.push (.var rBlks) (.var (base + 3))))
                .skip)
              (.assign (base + 2) (.add (.var (base + 2)) (.const 1)))))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var (base + 2)) (.var (base + 1)))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 65 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by
    intro env ⟨⟨hLM, hLH, hLSub, hLQ, b, hb, hB, hBl⟩, hcond⟩
    have hblt : b < Q := by
      rw [(evalExpr_eLt_nat env (base + 2) (base + 1) hB hLQ).1] at hcond
      exact of_decide_eq_true hcond
    have hbh_le : (b + 1) * h ≤ L :=
      le_trans (Nat.mul_le_mul_right h hblt) (Nat.div_mul_le_self L h)
    have hbh_add : b * h + h ≤ L := by linarith only [hbh_le, show (b + 1) * h = b * h + h by ring]
    set InvIn : (ℕ → Val) → Prop := fun e =>
      e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rSub = valOfList valOfEdge sub ∧
      e (base + 1) = valOfNat Q ∧ e (base + 2) = valOfNat b ∧
      e rBlks = valOfList (valOfList valOfEdge) ((blksAt b).take M) ∧
      e (base + 5) = valOfNat (b * h) ∧
      ∃ j ≤ h, e (base + 4) = valOfNat j ∧
        e (base + 3) = valOfList valOfEdge ((sub.drop (b * h)).take j)
    set VIn : (ℕ → Val) → ℕ := fun e =>
      match natOfVal (e (base + 4)) with
      | some j => h - j
      | none => 0
    set inList : List (ℕ × Expr) :=
      [(base + 6, .add (.var (base + 5)) (.var (base + 4))),
       (base + 7, .get (.var rSub) (.var (base + 6))),
       (base + 3, .push (.var (base + 3)) (.var (base + 7))),
       (base + 4, .add (.var (base + 4)) (.const 1))]
    have hInStep : ∀ e j (hj : j < h),
        e rSub = valOfList valOfEdge sub → e (base + 5) = valOfNat (b * h) →
        e (base + 4) = valOfNat j → e (base + 3) = valOfList valOfEdge ((sub.drop (b * h)).take j) →
        have hidx : b * h + j < sub.length := by omega
        let eCur := sub[b * h + j]'hidx
        let e1 := envSet e (base + 6) (valOfNat (b * h + j))
        let e2 := envSet e1 (base + 7) (valOfEdge eCur)
        let e3 := envSet e2 (base + 3) (valOfList valOfEdge ((sub.drop (b * h)).take (j + 1)))
        (evalAssigns e inList).1 = envSet e3 (base + 4) (valOfNat (j + 1)) ∧
        (evalAssigns e inList).2 ≤ 20 * (L + 2) * (h + 2) * (R + 2) := by
      intro e j hj hS1 hOff1 hJ1 hBlk1
      have hidx : b * h + j < sub.length := by omega
      set eCur := sub[b * h + j]'hidx
      have ha1 := evalExpr_add_nat e (base + 5) (base + 4) hOff1 hJ1
      set e1 := envSet e (base + 6) (valOfNat (b * h + j))
      have hg1 := evalExpr_get e1 rSub (base + 6)
        (by dsimp only [e1]; rw [envSet_ne _ (by omega : rSub ≠ base + 6), hS1, valOfList_eq_arr])
        (by dsimp only [e1]; rw [envSet_self])
      have hgetD : (sub.map valOfEdge).getD (b * h + j) (.int 0) = valOfEdge eCur := by
        simp [List.getD, hidx, eCur]
      rw [hgetD, ← valOfList_eq_arr] at hg1
      set e2 := envSet e1 (base + 7) (valOfEdge eCur)
      have hp1 := evalExpr_push_var e2 (base + 3) (base + 7) (v := valOfEdge eCur)
        (by dsimp only [e2, e1]; rw [envSet_ne _ (by omega : base + 3 ≠ base + 7),
            envSet_ne _ (by omega : base + 3 ≠ base + 6), hBlk1, valOfList_eq_arr])
        (by dsimp only [e2]; rw [envSet_self])
      have htakeSucc : ((sub.drop (b * h)).take j).map valOfEdge ++ [valOfEdge eCur] =
          ((sub.drop (b * h)).take (j + 1)).map valOfEdge := by
        have hjdrop : j < (sub.drop (b * h)).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hjdrop, List.getElem_drop, List.map_append, List.map_singleton]
      rw [htakeSucc, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp1
      set e3 := envSet e2 (base + 3) (valOfList valOfEdge ((sub.drop (b * h)).take (j + 1)))
      have ha2 := evalExpr_add_one e3 (base + 4)
        (by dsimp only [e3, e2, e1]; rw [envSet_ne _ (by omega : base + 4 ≠ base + 3),
            envSet_ne _ (by omega : base + 4 ≠ base + 7), envSet_ne _ (by omega : base + 4 ≠ base + 6), hJ1])
      simp only [inList]
      rw [evalAssigns_cons_eq ha1, evalAssigns_cons_eq hg1, evalAssigns_cons_eq hp1,
        evalAssigns_singleton_eq ha2]
      refine ⟨rfl, ?_⟩
      have hblBlk := hbl_blk ((sub.drop (b * h)).take j) (by simp; omega)
      have hblE : (valOfEdge eCur).bitLen ≤ 2 * R + 7 :=
        le_trans (bitLen_valOfEdge_le eCur) (by have := nat_size_le_self' R; omega)
      have hsb : (b * h).size ≤ L := le_trans (nat_size_mono' (by omega : b * h ≤ L)) (nat_size_le_self' L)
      have hsj : j.size ≤ h := le_trans (nat_size_mono' (le_of_lt hj)) (nat_size_le_self' h)
      have hsi : (b * h + j).size ≤ L := le_trans (nat_size_mono' (le_of_lt hidx)) (nat_size_le_self' L)
      simp only [bitLen_valOfNat]
      have hAll : 3 + (2 * (L + 2) + 2 * (h + 2)) + (2 * (1 + L * (2 * R + 8)) + 2 * (L + 2)) +
          (2 * (1 + h * (2 * R + 8)) + 2 * (2 * R + 7)) + (2 * (h + 2) + 6) ≤
          20 * (L + 2) * (h + 2) * (R + 2) := by
        clear * -; ring_nf; omega
      linarith only [hbl_sub, hblBlk, hblE, hsb, hsj, hsi, hAll]
    have hInLoop := detSpec_while_uniform (eLt (.var (base + 4)) (.var rH)) (seqAssigns inList)
      InvIn VIn
      (fun _ => 20 * (L + 2) * (h + 2) * (R + 2))
      (23 * (L + 2) * (h + 2) * (R + 2))
      (5 * h + 17)
      (detSpec_weaken (detSpec_seqAssigns inList _) (fun _ _ => trivial) (by
        rintro e e' ⟨⟨hM1, hH1, hS1, hQ1, hB1, hBl1, hOff1, j, hj, hJ1, hBlk1⟩, hcnd⟩ rfl _
        have hjlt : j < h := by
          rw [(evalExpr_eLt_nat e (base + 4) rH hJ1 hH1).1] at hcnd
          exact of_decide_eq_true hcnd
        rw [(hInStep e j hjlt hS1 hOff1 hJ1 hBlk1).1]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 4), envSet_ne _ (by omega : rM ≠ base + 3),
            envSet_ne _ (by omega : rM ≠ base + 7), envSet_ne _ (by omega : rM ≠ base + 6), hM1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 4), envSet_ne _ (by omega : rH ≠ base + 3),
            envSet_ne _ (by omega : rH ≠ base + 7), envSet_ne _ (by omega : rH ≠ base + 6), hH1],
          by simp [envSet_ne _ (by omega : rSub ≠ base + 4), envSet_ne _ (by omega : rSub ≠ base + 3),
            envSet_ne _ (by omega : rSub ≠ base + 7), envSet_ne _ (by omega : rSub ≠ base + 6), hS1],
          by simp [hQ1],
          by simp [hB1],
          by simp [envSet_ne _ (by omega : rBlks ≠ base + 4), envSet_ne _ (by omega : rBlks ≠ base + 3),
            envSet_ne _ (by omega : rBlks ≠ base + 7), envSet_ne _ (by omega : rBlks ≠ base + 6), hBl1],
          by simp [hOff1],
          j + 1, by omega, by simp, by simp⟩, ?_⟩
        simp only [VIn, envSet_self, hJ1, natOfVal_valOfNat]; omega)
        (by
          rintro e ⟨⟨_, hH1, hS1, _, _, _, hOff1, j, _, hJ1, hBlk1⟩, hcnd⟩
          have hjlt : j < h := by
            rw [(evalExpr_eLt_nat e (base + 4) rH hJ1 hH1).1] at hcnd
            exact of_decide_eq_true hcnd
          exact (hInStep e j hjlt hS1 hOff1 hJ1 hBlk1).2))
      (by
        rintro e ⟨_, hH1, _, _, _, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 4) rH hJ1 hH1 hj
        have hsh := nat_size_le_self' h
        have hG : 5 * h + 17 ≤ 3 * ((L + 2) * (h + 2) * (R + 2)) := by clear * -; ring_nf; omega
        have h20 : 20 * (L + 2) * (h + 2) * (R + 2) = 20 * ((L + 2) * (h + 2) * (R + 2)) := by ring
        have h23 : 23 * (L + 2) * (h + 2) * (R + 2) = 23 * ((L + 2) * (h + 2) * (R + 2)) := by ring
        omega)
      (by
        rintro e ⟨_, hH1, _, _, _, _, _, j, hj, hJ1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 4) rH hJ1 hH1 hj
        have hsh := nat_size_le_self' h; omega)
    -- Push block if len(rBlks) < M, then increment b
    let AfterIn : (ℕ → Val) → Prop := fun e =>
      e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rSub = valOfList valOfEdge sub ∧
      e (base + 1) = valOfNat Q ∧ e (base + 2) = valOfNat b ∧
      e rBlks = valOfList (valOfList valOfEdge) ((blksAt b).take M) ∧
      e (base + 3) = valOfList valOfEdge ((sub.drop (b * h)).take h)
    let AfterLen : (ℕ → Val) → Prop := fun e =>
      AfterIn e ∧ e (base + 6) = valOfNat ((blksAt b).take M).length
    let AfterPush : (ℕ → Val) → Prop := fun e =>
      e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rSub = valOfList valOfEdge sub ∧
      e (base + 1) = valOfNat Q ∧ e (base + 2) = valOfNat b ∧
      e rBlks = valOfList (valOfList valOfEdge) ((blksAt (b + 1)).take M)
    have hLen : DetSpec (.assign (base + 6) (.len (.var rBlks))) AfterIn (fun _ e' => AfterLen e')
        (fun _ => 2 * (1 + M * (2 + h * (2 * R + 8)))) := by
      refine detSpec_weaken (detSpec_assign (base + 6) (.len (.var rBlks)) AfterIn) (fun _ h => h) ?_ ?_
      · rintro e e' ⟨hM1, hH1, hS1, hQ1, hB1, hBl1, hBlk1⟩ rfl _
        have hl := evalExpr_len e rBlks (by rw [hBl1, valOfList_eq_arr])
        simp only [List.length_map, ← valOfList_eq_arr] at hl
        rw [hl]
        exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 6), hM1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 6), hH1],
          by simp [envSet_ne _ (by omega : rSub ≠ base + 6), hS1],
          by simp [hQ1],
          by simp [hB1],
          by simp [envSet_ne _ (by omega : rBlks ≠ base + 6), hBl1],
          by simp [hBlk1]⟩, by simp⟩
      · rintro e ⟨_, _, _, _, _, hBl1, _⟩
        have hl := evalExpr_len e rBlks (by rw [hBl1, valOfList_eq_arr])
        rw [← valOfList_eq_arr] at hl; rw [hl]; dsimp only
        have := hbl_blks b hb; omega
    have hItePush : DetSpec
        (.ite (eLt (.var (base + 6)) (.var rM)) (.assign rBlks (.push (.var rBlks) (.var (base + 3)))) .skip)
        AfterLen (fun _ e' => AfterPush e')
        (fun _ => 2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (1 + h * (2 * R + 8)) + 5 * M + 20) := by
      refine detSpec_ite_const
        (Bt := 2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (1 + h * (2 * R + 8))) (Bf := 1)
        (detSpec_weaken (detSpec_assign rBlks (.push (.var rBlks) (.var (base + 3))) _) (fun _ _ => trivial) (by
          rintro e e' ⟨⟨⟨hM1, hH1, hS1, hQ1, hB1, hBl1, hBlk1⟩, hL1⟩, hcnd⟩ rfl _
          have hltM : ((blksAt b).take M).length < M := by
            rw [(evalExpr_eLt_nat e (base + 6) rM hL1 hM1).1] at hcnd
            exact of_decide_eq_true hcnd
          have hp := evalExpr_push_var e rBlks (base + 3)
            (v := valOfList valOfEdge ((sub.drop (b * h)).take h))
            (by rw [hBl1, valOfList_eq_arr]) hBlk1
          rw [hp]
          exact ⟨by simp [envSet_ne _ hBlksM.symm, hM1],
            by simp [envSet_ne _ hBlksH.symm, hH1],
            by simp [envSet_ne _ hBlksSub.symm, hS1],
            by simp [envSet_ne _ (by omega : base + 1 ≠ rBlks), hQ1],
            by simp [envSet_ne _ (by omega : base + 2 ≠ rBlks), hB1],
            by simp only [envSet_self]; rw [hblks_succ b, list_take_append_singleton, if_pos hltM]; simp [valOfList]⟩)
          (by
            rintro e ⟨⟨⟨_, _, _, _, _, hBl1, hBlk1⟩, _⟩, _⟩
            have hp := evalExpr_push_var e rBlks (base + 3)
              (v := valOfList valOfEdge ((sub.drop (b * h)).take h))
              (by rw [hBl1, valOfList_eq_arr]) hBlk1
            rw [← valOfList_eq_arr] at hp; rw [hp]; dsimp only
            have h1 := hbl_blks b hb
            have h2 := hbl_blk ((sub.drop (b * h)).take h) (by simp)
            omega))
        (detSpec_weaken (detSpec_skip _) (fun _ _ => trivial) (by
          rintro e e' ⟨⟨⟨hM1, hH1, hS1, hQ1, hB1, hBl1, _⟩, hL1⟩, hcnd⟩ hEq _
          subst e'
          have hnlt : ¬ ((blksAt b).take M).length < M := by
            rw [(evalExpr_eLt_nat e (base + 6) rM hL1 hM1).1] at hcnd
            exact of_decide_eq_false hcnd
          exact ⟨hM1, hH1, hS1, hQ1, hB1, by rw [hblks_succ b, list_take_append_singleton, if_neg hnlt]; exact hBl1⟩)
          (fun _ _ => le_rfl))
        (by
          rintro e ⟨⟨hM1, _, _, _, _, _, _⟩, hL1⟩
          have hguard := evalExpr_eLt_nat_cost_le e (base + 6) rM hL1 hM1 (by simp)
          have hsM := nat_size_le_self' M
          have hmax : max (2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (1 + h * (2 * R + 8))) 1 =
              2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (1 + h * (2 * R + 8)) := Nat.max_eq_left (by omega)
          rw [hmax]; omega)
    have hIncB : DetSpec (.assign (base + 2) (.add (.var (base + 2)) (.const 1)))
        AfterPush (fun _ e' => InvOut e' ∧ VOut e' < VOut env) (fun _ => 2 * (L + 2) + 6) := by
      refine detSpec_weaken (detSpec_assign (base + 2) (.add (.var (base + 2)) (.const 1)) AfterPush)
        (fun _ h => h) ?_ ?_
      · rintro e e' ⟨hM1, hH1, hS1, hQ1, hB1, hBl1⟩ rfl _
        rw [evalExpr_add_one e (base + 2) hB1]
        refine ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 2), hM1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 2), hH1],
          by simp [envSet_ne _ (by omega : rSub ≠ base + 2), hS1],
          by simp [hQ1],
          b + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rBlks ≠ base + 2), hBl1]⟩, ?_⟩
        simp only [VOut, envSet_self, hB, natOfVal_valOfNat]; omega
      · rintro e ⟨_, _, _, _, hB1, _⟩
        rw [evalExpr_add_one e (base + 2) hB1]; simp only [bitLen_valOfNat]
        have : b.size ≤ L := le_trans (nat_size_mono' (le_trans hb hQ_le)) (nat_size_le_self' L)
        omega
    have hTail1 := detSpec_seq_chain hItePush hIncB
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (1 + h * (2 * R + 8)) + 5 * M + 2 * (L + 2) + 27)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have hTail := detSpec_seq_chain hLen hTail1
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 30 * (L + 2) * (M + 2) * (h + 2) * (R + 2))
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by clear * -; ring_nf; omega)
    have hMid := detSpec_seq
      (detSpec_weaken hInLoop (fun _ h => h) (by
        rintro _ e _ ⟨⟨hM1, hH1, hS1, hQ1, hB1, hBl1, _, j, hj, hJ1, hBlk1⟩, hcnd⟩ _
        have hnlt : ¬ j < h := by
          rw [(evalExpr_eLt_nat e (base + 4) rH hJ1 hH1).1] at hcnd
          exact of_decide_eq_false hcnd
        have hjh : j = h := by omega
        subst hjh; exact ⟨hM1, hH1, hS1, hQ1, hB1, hBl1, hBlk1⟩) (fun _ _ => le_rfl))
      hTail
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun e => 1 + (VIn e * (23 * (L + 2) * (h + 2) * (R + 2)) + (5 * h + 17)) +
        30 * (L + 2) * (M + 2) * (h + 2) * (R + 2))
      (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
    have hFull := detSpec_seq
      (detSpec_seqAssigns [(base + 3, .emptyArr), (base + 4, .const 0),
                           (base + 5, .mul (.var (base + 2)) (.var rH))] (fun e => e = env))
      hMid
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 65 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2))
      (by
        rintro e e₁ hEq rfl _; subst hEq
        have hm := evalExpr_mul_nat (envSet (envSet e (base + 3) (.arr [])) (base + 4) (valOfNat 0))
          (base + 2) rH
          (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 4), envSet_ne _ (by omega : base + 2 ≠ base + 3), hB])
          (by rw [envSet_ne _ (by omega : rH ≠ base + 4), envSet_ne _ (by omega : rH ≠ base + 3), hLH])
        rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq (evalExpr_const_zero _),
          evalAssigns_singleton_eq hm]
        exact ⟨by simp [envSet_ne _ (by omega : rM ≠ base + 5), envSet_ne _ (by omega : rM ≠ base + 4),
            envSet_ne _ (by omega : rM ≠ base + 3), hLM],
          by simp [envSet_ne _ (by omega : rH ≠ base + 5), envSet_ne _ (by omega : rH ≠ base + 4),
            envSet_ne _ (by omega : rH ≠ base + 3), hLH],
          by simp [envSet_ne _ (by omega : rSub ≠ base + 5), envSet_ne _ (by omega : rSub ≠ base + 4),
            envSet_ne _ (by omega : rSub ≠ base + 3), hLSub],
          by simp [hLQ],
          by simp [hB],
          by simp [envSet_ne _ (by omega : rBlks ≠ base + 5), envSet_ne _ (by omega : rBlks ≠ base + 4),
            envSet_ne _ (by omega : rBlks ≠ base + 3), hBl],
          by simp, 0, Nat.zero_le h,
          by simp,
          by simp [valOfList]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ hEq rfl _; subst hEq
        have hm := evalExpr_mul_nat (envSet (envSet e (base + 3) (.arr [])) (base + 4) (valOfNat 0))
          (base + 2) rH
          (by rw [envSet_ne _ (by omega : base + 2 ≠ base + 4), envSet_ne _ (by omega : base + 2 ≠ base + 3), hB])
          (by rw [envSet_ne _ (by omega : rH ≠ base + 4), envSet_ne _ (by omega : rH ≠ base + 3), hLH])
        rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq (evalExpr_const_zero _),
          evalAssigns_singleton_eq hm]
        simp only [VIn, envSet_ne _ (by omega : base + 4 ≠ base + 5), envSet_self,
          natOfVal_valOfNat, Nat.sub_zero, bitLen_valOfNat]
        set W := (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)
        have hsb : b.size ≤ L := le_trans (nat_size_mono' (le_trans hb hQ_le)) (nat_size_le_self' L)
        have hsh : h.size ≤ h := nat_size_le_self' h
        have hMul : (b.size + 2) * (h.size + 2) ≤ (L + 2) * (h + 2) := Nat.mul_le_mul (by omega) (by omega)
        have h1 : h * (23 * (L + 2) * (h + 2) * (R + 2)) ≤ 23 * W := by
          have hM1 : 1 ≤ M + 2 := by omega
          calc h * (23 * (L + 2) * (h + 2) * (R + 2))
              ≤ (h + 2) * (23 * (L + 2) * (h + 2) * (R + 2)) := Nat.mul_le_mul_right _ (by omega)
            _ = 23 * ((L + 2) * 1 * (h + 2) ^ 2 * (R + 2)) := by ring
            _ ≤ 23 * W := Nat.mul_le_mul_left 23 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM1)))
        have h2 : 30 * (L + 2) * (M + 2) * (h + 2) * (R + 2) ≤ 30 * W := by
          have hh2 : h + 2 ≤ (h + 2) ^ 2 := by clear * -; ring_nf; omega
          calc 30 * (L + 2) * (M + 2) * (h + 2) * (R + 2)
              = 30 * ((L + 2) * (M + 2) * (h + 2) * (R + 2)) := by ring
            _ ≤ 30 * W := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh2))
        have h3 : 1 + (2 + 1 + 2 + ((L + 2) + (h + 2) + (L + 2) * (h + 2))) + (1 + (5 * h + 17)) ≤ 12 * W := by
          have : 1 + (2 + 1 + 2 + ((L + 2) + (h + 2) + (L + 2) * (h + 2))) + (1 + (5 * h + 17)) ≤
              12 * ((L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by clear * -; ring_nf; omega
          exact this
        have h65 : 65 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2) = 65 * W := by ring
        linarith only [hsb, hsh, hMul, h1, h2, h3, h65])
    exact hFull env rfl
  have hOutLoop := detSpec_while_uniform (eLt (.var (base + 2)) (.var (base + 1))) _ InvOut VOut
    (fun _ => 65 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2))
    (67 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2))
    (5 * L + 17)
    hOutBody
    (by
      rintro env ⟨_, _, _, hLQ, b, hb, hB, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 2) (base + 1) hB hLQ hb
      have hsQ : Q.size ≤ L := le_trans (nat_size_mono' hQ_le) (nat_size_le_self' L)
      have hG : 5 * L + 17 ≤ 2 * ((L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by clear * -; ring_nf; omega
      have h65 : 65 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2) = 65 * ((L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by ring
      have h67 : 67 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2) = 67 * ((L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by ring
      omega)
    (by
      rintro env ⟨_, _, _, hLQ, b, hb, hB, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 2) (base + 1) hB hLQ hb
      have hsQ : Q.size ≤ L := le_trans (nat_size_mono' hQ_le) (nat_size_le_self' L)
      omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(base, .len (.var rSub)), (base + 1, .div (.var base) (.var rH)), (base + 2, .const 0)] _)
    hOutLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLM, hLH, hLSub, hLBl⟩ rfl _
    have hlen := evalExpr_len env rSub (by rw [hLSub, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    have hdiv := evalExpr_div_nat (envSet env base (valOfNat L)) base rH
      (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : rH ≠ base), hLH])
    rw [evalAssigns_cons_eq hlen, evalAssigns_cons_eq hdiv,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rM ≠ base + 2), envSet_ne _ (by omega : rM ≠ base + 1),
        envSet_ne _ (by omega : rM ≠ base), hLM],
      by simp [envSet_ne _ (by omega : rH ≠ base + 2), envSet_ne _ (by omega : rH ≠ base + 1),
        envSet_ne _ (by omega : rH ≠ base), hLH],
      by simp [envSet_ne _ (by omega : rSub ≠ base + 2), envSet_ne _ (by omega : rSub ≠ base + 1),
        envSet_ne _ (by omega : rSub ≠ base), hLSub],
      by simp [Q],
      0, Nat.zero_le Q, by simp,
      by simp [envSet_ne _ (by omega : rBlks ≠ base + 2), envSet_ne _ (by omega : rBlks ≠ base + 1),
        envSet_ne _ (by omega : rBlks ≠ base), hLBl, blksAt]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨_, _, _, hLQ, b, hb, hB, hBl⟩, hcnd⟩ _ _
    have hnlt : ¬ b < Q := by
      rw [(evalExpr_eLt_nat env₂ (base + 2) (base + 1) hB hLQ).1] at hcnd
      exact of_decide_eq_false hcnd
    have hbQ : b = Q := by omega
    subst hbQ; rw [hBl, hblks_full]
  · rintro env env₁ ⟨_, hLH, hLSub, _⟩ rfl _
    have hlen := evalExpr_len env rSub (by rw [hLSub, valOfList_eq_arr])
    simp only [List.length_map, ← valOfList_eq_arr] at hlen
    have hdiv := evalExpr_div_nat (envSet env base (valOfNat L)) base rH
      (by rw [envSet_self]) (by rw [envSet_ne _ (by omega : rH ≠ base), hLH])
    rw [evalAssigns_cons_eq hlen, evalAssigns_cons_eq hdiv,
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [VOut, envSet_self, natOfVal_valOfNat, Nat.sub_zero, bitLen_valOfNat]
    set W := (L + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2)
    have hsL := nat_size_le_self' L
    have hsh := nat_size_le_self' h
    have hMul : (L.size + 2) * (h.size + 2) ≤ (L + 2) * (h + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hLoopBd : Q * (67 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) ≤ 67 * W := by
      calc Q * (67 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2))
          ≤ (L + 2) * (67 * (L + 2) * (M + 2) * (h + 2) ^ 2 * (R + 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = 67 * W := by ring
    have hRem : 1 + (2 + 2 * (1 + L * (2 * R + 8)) + ((L + 2) + (h + 2) + (L + 2) * (h + 2)) + 2) +
        (5 * L + 17) ≤ 13 * W := by
      have : 1 + (2 + 2 * (1 + L * (2 * R + 8)) + ((L + 2) + (h + 2) + (L + 2) * (h + 2)) + 2) +
          (5 * L + 17) ≤ 13 * ((L + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2)) := by clear * -; ring_nf; omega
      exact this
    have h80 : 80 * (L + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) = 80 * W := by ring
    linarith only [hbl_sub, hsL, hsh, hMul, hLoopBd, hRem, h80]

/-- Filter `colored` for bin colour `c`, chunk into full `h`-blocks, and append to `rBlks`
(capped at `M` blocks). Modifies `rBlks` and `base .. base + 8`. -/
def progChunkPush (rM rH rColored rC rBlks base : ℕ) : DetProg :=
  .seq (progChunkFilter rColored rC base (base + 1))
    (progChunkEmit rM rH base rBlks (base + 1))

lemma progChunkPush_mods (rM rH rColored rC rBlks base : ℕ) :
    (progChunkPush rM rH rColored rC rBlks base).mods ⊆ insert rBlks (Finset.Ico base (base + 9)) := by
  intro r hr
  simp only [progChunkPush, Stmt.mods, Finset.mem_union] at hr
  rcases hr with h1 | h2
  · have := progChunkFilter_mods rColored rC base (base + 1) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this ⊢; omega
  · have := progChunkEmit_mods rM rH base rBlks (base + 1) h2
    simp only [Finset.mem_insert, Finset.mem_Ico] at this ⊢; omega

theorem progChunkPush_spec (rM rH rColored rC rBlks base : ℕ)
    (hM : rM < base) (hH : rH < base) (hCol : rColored < base) (hC : rC < base) (hBlks : rBlks < base)
    (hBlksM : rBlks ≠ rM) (hBlksH : rBlks ≠ rH) (_ : rBlks ≠ rColored) (_ : rBlks ≠ rC)
    {R : ℕ} (M h : ℕ) (hh : 0 < h) (colored : List ((Fin R × Fin R) × ℕ)) (c U : ℕ)
    (hU : ∀ p ∈ colored, p.2 ≤ U) (hcU : c ≤ U)
    (accBlks : List (List (Fin R × Fin R))) (hAccLen : ∀ blk ∈ accBlks, blk.length = h) :
    DetSpec (progChunkPush rM rH rColored rC rBlks base)
      (fun env =>
        env rM = valOfNat M ∧ env rH = valOfNat h ∧
        env rColored = valOfList valOfColoredEdge colored ∧ env rC = valOfNat c ∧
        env rBlks = valOfList (valOfList valOfEdge) (accBlks.take M))
      (fun _ env' =>
        env' rBlks = valOfList (valOfList valOfEdge)
          ((accBlks ++ chunkFull h ((colored.filter fun p => p.2 == c).map Prod.fst)).take M))
      (fun _ => 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (U + 3)) := by
  set sub := (colored.filter fun p => p.2 == c).map Prod.fst
  have hsub_le : sub.length ≤ colored.length := by
    simp only [sub, List.length_map]; exact List.length_filter_le _ _
  have h1 := detSpec_weaken
    (progChunkFilter_spec rColored rC base (base + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) colored c U hU hcU)
    (Pre' := fun env => env rM = valOfNat M ∧ env rH = valOfNat h ∧
      env rColored = valOfList valOfColoredEdge colored ∧ env rC = valOfNat c ∧
      env rBlks = valOfList (valOfList valOfEdge) (accBlks.take M))
    (Post' := fun _ env₁ => env₁ rM = valOfNat M ∧ env₁ rH = valOfNat h ∧
      env₁ base = valOfList valOfEdge sub ∧
      env₁ rBlks = valOfList (valOfList valOfEdge) (accBlks.take M))
    (fun _ h => ⟨h.2.2.1, h.2.2.2.1⟩)
    (fun env env₁ h hS hfr => by
      have hfr' := frame_of_mods_Ico (progChunkFilter_mods rColored rC base (base + 1)) hfr
      exact ⟨by rw [hfr' rM (by omega) (by omega), h.1],
        by rw [hfr' rH (by omega) (by omega), h.2.1],
        hS,
        by rw [hfr' rBlks (by omega) (by omega), h.2.2.2.2]⟩)
    (fun _ _ => le_rfl)
  have h2 := progChunkEmit_spec rM rH base rBlks (base + 1) (by omega) (by omega) (by omega)
    (by omega) hBlksM hBlksH (by omega) M h hh sub accBlks hAccLen
  refine detSpec_seq_chain h1 h2 (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => ?_)
  set W := (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (U + 3)
  have hA : 40 * (colored.length + 2) ^ 2 * (R + 2) * (U + 3) ≤ 10 * W := by
    have hMh : 4 ≤ (M + 2) * (h + 2) ^ 2 := by clear * -; ring_nf; omega
    calc 40 * (colored.length + 2) ^ 2 * (R + 2) * (U + 3)
        = 10 * ((colored.length + 2) ^ 2 * 4 * (R + 2) * (U + 3)) := by ring
      _ ≤ 10 * ((colored.length + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2) * (R + 2) * (U + 3)) :=
          Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMh)))
      _ = 10 * W := by ring
  have hB : 80 * (sub.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ≤ 80 * W := by
    have hL2 : (sub.length + 2) ^ 2 ≤ (colored.length + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hU1 : 1 ≤ U + 3 := by omega
    calc 80 * (sub.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2)
        = 80 * ((sub.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * 1) := by ring
      _ ≤ 80 * W := Nat.mul_le_mul_left 80 (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL2))) hU1)
  have h1W : 1 ≤ W := by
    have h1' : 1 ≤ (colored.length + 2) ^ 2 * (M + 2) := by clear * -; ring_nf; omega
    have h2' : 1 ≤ (h + 2) ^ 2 * (R + 2) * (U + 3) := by clear * -; ring_nf; omega
    have : 1 * 1 ≤ ((colored.length + 2) ^ 2 * (M + 2)) * ((h + 2) ^ 2 * (R + 2) * (U + 3)) :=
      Nat.mul_le_mul h1' h2'
    have hEq : ((colored.length + 2) ^ 2 * (M + 2)) * ((h + 2) ^ 2 * (R + 2) * (U + 3)) = W := by ring
    omega
  have h100 : 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (U + 3) = 100 * W := by ring
  omega

/-- Compute the first `M` blocks `(allBlocks C a R B h).take M` into `rOut`.
Modifies `rOut` and `base .. base + 24`. -/
def progAllBlocks (C rM rH rA rR rB rPts rCols rOut base : ℕ) : DetProg :=
  .seq (.assign (base + 8) (.const 24))
    (.seq (progPowReg (base + 8) rA base (base + 9))
      (.seq (.assign (base + 8) (.const ((2 * C : ℕ) : ℤ)))
        (.seq (progPowReg (base + 8) rA (base + 1) (base + 9))
          (.seq (seqAssigns
              [(base + 1, .mul (.var (base + 1)) (.var base)),
               (base + 8, .div (.var rR) (.var rB)),
               (base + 8, .mul (.const 2) (.var (base + 8))),
               (base + 2, .add (.var (base + 8)) (.const 1)),
               (rOut, .emptyArr),
               (base + 3, .const 0)])
            (.while (eLt (.var (base + 3)) (.var (base + 1)))
              (.seq (progClassEdges C rA rR rPts rCols base (base + 3) (base + 4) (base + 8))
                (.seq (progGreedyBinColor rB (base + 4) (base + 5) (base + 8))
                  (.seq (.assign (base + 6) (.const 0))
                    (.seq (.while (eLt (.var (base + 6)) (.var (base + 2)))
                        (.seq (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
                          (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))))
                      (.assign (base + 3) (.add (.var (base + 3)) (.const 1))))))))))))

lemma progAllBlocks_mods (C rM rH rA rR rB rPts rCols rOut base : ℕ) :
    (progAllBlocks C rM rH rA rR rB rPts rCols rOut base).mods ⊆
      insert rOut (Finset.Ico base (base + 25)) := by
  intro r hr
  simp only [progAllBlocks, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with rfl | h1 | rfl | h2 | (rfl | rfl | rfl | rfl | rfl | rfl) | h3
  · omega
  · have := progPowReg_mods (base + 8) rA base (base + 9) h1
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · omega
  · have := progPowReg_mods (base + 8) rA (base + 1) (base + 9) h2
    simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h3 with hCE | hGB | rfl | (hCP | rfl) | rfl
    · have := progClassEdges_mods C rA rR rPts rCols base (base + 3) (base + 4) (base + 8) hCE
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · have := progGreedyBinColor_mods rB (base + 4) (base + 5) (base + 8) hGB
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · have := progChunkPush_mods rM rH (base + 5) (base + 6) rOut (base + 8) hCP
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · omega

private def clsBlocksUpToDef (C a R B h k c : ℕ) : List (List (Fin R × Fin R)) :=
  (List.range c).flatMap fun c' =>
    chunkFull h (((greedyBinColor B (classEdges C a R (greedyColorLeft C a R) k)).filter fun p => p.2 == c').map Prod.fst)

private def allBlocksUpToDef (C a R B h k : ℕ) : List (List (Fin R × Fin R)) :=
  (List.range k).flatMap fun k' => clsBlocksUpToDef C a R B h k' (2 * (R / B) + 1)

private lemma alg_444 (m h r : ℕ) :
    (2 * r ^ 2) * (222 * m * h ^ 2 * r ^ 4) = 444 * (m * h ^ 2 * r ^ 6 * 1) := by ring

private lemma progAllBlocks_body (C rM rH rA rR rB rPts rCols rOut base : ℕ)
    (hC : 0 < C)
    (hM : rM < base) (hH : rH < base) (hA : rA < base) (hR : rR < base) (hB : rB < base)
    (hPts : rPts < base) (hCols : rCols < base) (hOut : rOut < base)
    (hOutM : rOut ≠ rM) (hOutH : rOut ≠ rH) (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR)
    (hOutB : rOut ≠ rB) (hOutPts : rOut ≠ rPts) (hOutCols : rOut ≠ rCols)
    (M h a R B : ℕ) (hh : 0 < h) (hRCa : R ≤ C ^ a) :
    let numCls := (2 * C) ^ a * 24 ^ a
    let numBC := 2 * (R / B) + 1
    let KeepBase : (ℕ → Val) → Prop := fun e =>
      e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rA = valOfNat a ∧
      e rR = valOfNat R ∧ e rB = valOfNat B ∧
      e rPts = valOfPts C a R ∧ e rCols = valOfList valOfNat (greedyColorLeftList C a R) ∧
      e base = valOfNat (24 ^ a) ∧ e (base + 1) = valOfNat numCls ∧ e (base + 2) = valOfNat numBC
    let InvOut : (ℕ → Val) → Prop := fun env =>
      KeepBase env ∧ ∃ k ≤ numCls, env (base + 3) = valOfNat k ∧
        env rOut = valOfList (valOfList valOfEdge) ((allBlocksUpToDef C a R B h k).take M)
    let VOut : (ℕ → Val) → ℕ := fun env =>
      match natOfVal (env (base + 3)) with
      | some k => numCls - k
      | none => 0
    DetSpec
      (.seq (progClassEdges C rA rR rPts rCols base (base + 3) (base + 4) (base + 8))
        (.seq (progGreedyBinColor rB (base + 4) (base + 5) (base + 8))
          (.seq (.assign (base + 6) (.const 0))
            (.seq (.while (eLt (.var (base + 6)) (.var (base + 2)))
                (.seq (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
                  (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))))
              (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var (base + 3)) (.var (base + 1)))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 1100 * ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2)) := by
  dsimp only
  set col := greedyColorLeft C a R
  set numCls := (2 * C) ^ a * 24 ^ a
  set numBC := 2 * (R / B) + 1
  have hnumBC_le : numBC ≤ 2 * R + 1 := by
    have := Nat.div_le_self R B; omega
  have hs24a : (24 ^ a).size ≤ 5 * a + 1 := by
    have h1 := nat_size_pow_le 24 a; have h24 : (24 : ℕ).size = 5 := by decide
    rw [h24] at h1; omega
  have hs2Ca : ((2 * C) ^ a).size ≤ 2 * a * C + 1 := by
    have h1 := nat_size_pow_le (2 * C) a
    have h2 : a * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul_left a (nat_size_le_self' (2 * C))
    have h3 : a * (2 * C) = 2 * a * C := by ring
    omega
  have hsNumCls : numCls.size ≤ 2 * a * C + 5 * a + 2 := by
    have := nat_size_mul_le' ((2 * C) ^ a) (24 ^ a)
    change ((2 * C) ^ a * 24 ^ a).size ≤ 2 * a * C + 5 * a + 2
    omega
  let clsBlocksUpTo : ℕ → ℕ → List (List (Fin R × Fin R)) := clsBlocksUpToDef C a R B h
  let allBlocksUpTo : ℕ → List (List (Fin R × Fin R)) := allBlocksUpToDef C a R B h
  have hall_succ : ∀ k, allBlocksUpTo (k + 1) = allBlocksUpTo k ++ clsBlocksUpTo k numBC := fun k => by
    simp [allBlocksUpTo, allBlocksUpToDef, clsBlocksUpTo, numBC, List.range_succ, List.flatMap_append]
  have hcls_succ : ∀ k c, clsBlocksUpTo k (c + 1) =
      clsBlocksUpTo k c ++
        chunkFull h (((greedyBinColor B (classEdges C a R col k)).filter fun p => p.2 == c).map Prod.fst) :=
    fun k c => by simp [clsBlocksUpTo, clsBlocksUpToDef, col, List.range_succ, List.flatMap_append]
  have hblks_len : ∀ k c, ∀ blk ∈ allBlocksUpTo k ++ clsBlocksUpTo k c, blk.length = h := by
    intro k c blk hblk
    simp only [allBlocksUpTo, allBlocksUpToDef, clsBlocksUpTo, clsBlocksUpToDef,
      List.mem_append, List.mem_flatMap] at hblk
    rcases hblk with ⟨_, _, _, _, hmem⟩ | ⟨_, _, hmem⟩
    · exact chunkFull_block_length hh _ hmem
    · exact chunkFull_block_length hh _ hmem
  let KeepBase : (ℕ → Val) → Prop := fun e =>
    e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rA = valOfNat a ∧
    e rR = valOfNat R ∧ e rB = valOfNat B ∧
    e rPts = valOfPts C a R ∧ e rCols = valOfList valOfNat (greedyColorLeftList C a R) ∧
    e base = valOfNat (24 ^ a) ∧ e (base + 1) = valOfNat numCls ∧ e (base + 2) = valOfNat numBC
  let InvOut : (ℕ → Val) → Prop := fun env =>
    KeepBase env ∧ ∃ k ≤ numCls, env (base + 3) = valOfNat k ∧
      env rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k).take M)
  let VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 3)) with
    | some k => numCls - k
    | none => 0
  set StepW := (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2
  have hStepW_pos : 1 ≤ StepW := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_
    · exact Nat.pow_pos (by omega)
    · omega
    · exact Nat.pow_pos (by omega)
    · exact Nat.pow_pos (by omega)
    · omega
    · exact Nat.pow_pos (by omega)
  have hOutBody : DetSpec
      (.seq (progClassEdges C rA rR rPts rCols base (base + 3) (base + 4) (base + 8))
        (.seq (progGreedyBinColor rB (base + 4) (base + 5) (base + 8))
          (.seq (.assign (base + 6) (.const 0))
            (.seq (.while (eLt (.var (base + 6)) (.var (base + 2)))
                (.seq (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
                  (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))))
              (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))
      (fun env => InvOut env ∧ (evalExpr env (eLt (.var (base + 3)) (.var (base + 1)))).1.toBool = true)
      (fun env env' => InvOut env' ∧ VOut env' < VOut env)
      (fun _ => 1100 * StepW) := by
    intro env ⟨⟨hKB, k, hk, hK, hO⟩, hcond⟩
    have hklt : k < numCls := by
      rw [(evalExpr_eLt_nat env (base + 3) (base + 1) hK hKB.2.2.2.2.2.2.2.2.1).1] at hcond
      exact of_decide_eq_true hcond
    set es := classEdges C a R col k
    have hes_le : es.length ≤ R := classEdges_length_le hC hRCa k
    set colored := greedyBinColor B es
    have hcol_len : colored.length = es.length := greedyBinColor_length B es
    have hcol_le_U : ∀ p ∈ colored, p.2 ≤ 2 * R + 1 := fun p hp =>
      le_trans (greedyBinColor_col_le B es p hp) (by omega)
    let M1 : (ℕ → Val) → Prop := fun e =>
      KeepBase e ∧ e (base + 3) = valOfNat k ∧
      e rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k).take M) ∧
      e (base + 4) = valOfList valOfEdge es
    let M2 : (ℕ → Val) → Prop := fun e =>
      KeepBase e ∧ e (base + 3) = valOfNat k ∧
      e rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k).take M) ∧
      e (base + 5) = valOfList valOfColoredEdge colored
    set InvIn : (ℕ → Val) → Prop := fun e =>
      KeepBase e ∧ e (base + 3) = valOfNat k ∧ e (base + 5) = valOfList valOfColoredEdge colored ∧
      ∃ c ≤ numBC, e (base + 6) = valOfNat c ∧
        e rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k ++ clsBlocksUpTo k c).take M)
    set VIn : (ℕ → Val) → ℕ := fun e =>
      match natOfVal (e (base + 6)) with
      | some c => numBC - c
      | none => 0
    -- Step 1: progClassEdges
    have hCE : DetSpec (progClassEdges C rA rR rPts rCols base (base + 3) (base + 4) (base + 8))
        (fun e => e = env) (fun _ e₁ => M1 e₁)
        (fun _ => 280 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2) :=
      detSpec_weaken
        (progClassEdges_spec C rA rR rPts rCols base (base + 3) (base + 4) (base + 8) hC
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) a R k hk)
        (fun _ hEq => by
          subst hEq
          exact ⟨hKB.2.2.1, hKB.2.2.2.1, hKB.2.2.2.2.2.1, hKB.2.2.2.2.2.2.1,
            hKB.2.2.2.2.2.2.2.1, hK⟩)
        (fun e e₁ hEq hEs1 hfr => by
          subst hEq
          have hfr' := frame_of_mods_Ico
            (progClassEdges_mods C rA rR rPts rCols base (base + 3) (base + 4) (base + 8)) hfr
          exact ⟨⟨by rw [hfr' rM (by omega) (by omega), hKB.1],
            by rw [hfr' rH (by omega) (by omega), hKB.2.1],
            by rw [hfr' rA (by omega) (by omega), hKB.2.2.1],
            by rw [hfr' rR (by omega) (by omega), hKB.2.2.2.1],
            by rw [hfr' rB (by omega) (by omega), hKB.2.2.2.2.1],
            by rw [hfr' rPts (by omega) (by omega), hKB.2.2.2.2.2.1],
            by rw [hfr' rCols (by omega) (by omega), hKB.2.2.2.2.2.2.1],
            by rw [hfr' base (by omega) (by omega), hKB.2.2.2.2.2.2.2.1],
            by rw [hfr' (base + 1) (by omega) (by omega), hKB.2.2.2.2.2.2.2.2.1],
            by rw [hfr' (base + 2) (by omega) (by omega), hKB.2.2.2.2.2.2.2.2.2]⟩,
            by rw [hfr' (base + 3) (by omega) (by omega), hK],
            by rw [hfr' rOut (by omega) (by omega), hO], hEs1⟩)
        (fun _ _ => le_rfl)
    -- Step 2: progGreedyBinColor
    have hGB : DetSpec (progGreedyBinColor rB (base + 4) (base + 5) (base + 8))
        M1 (fun _ e₂ => M2 e₂)
        (fun _ => 150 * (es.length + 2) ^ 5 * (R + 2) * (B + 2)) :=
      detSpec_weaken
        (progGreedyBinColor_spec rB (base + 4) (base + 5) (base + 8)
          (by omega) (by omega) (by omega) (by omega) (by omega) B es)
        (fun _ h => ⟨h.1.2.2.2.2.1, h.2.2.2⟩)
        (fun e e₂ h hCol2 hfr => by
          have hfr' := frame_of_mods_Ico
            (progGreedyBinColor_mods rB (base + 4) (base + 5) (base + 8)) hfr
          exact ⟨⟨by rw [hfr' rM (by omega) (by omega), h.1.1],
            by rw [hfr' rH (by omega) (by omega), h.1.2.1],
            by rw [hfr' rA (by omega) (by omega), h.1.2.2.1],
            by rw [hfr' rR (by omega) (by omega), h.1.2.2.2.1],
            by rw [hfr' rB (by omega) (by omega), h.1.2.2.2.2.1],
            by rw [hfr' rPts (by omega) (by omega), h.1.2.2.2.2.2.1],
            by rw [hfr' rCols (by omega) (by omega), h.1.2.2.2.2.2.2.1],
            by rw [hfr' base (by omega) (by omega), h.1.2.2.2.2.2.2.2.1],
            by rw [hfr' (base + 1) (by omega) (by omega), h.1.2.2.2.2.2.2.2.2.1],
            by rw [hfr' (base + 2) (by omega) (by omega), h.1.2.2.2.2.2.2.2.2.2]⟩,
            by rw [hfr' (base + 3) (by omega) (by omega), h.2.1],
            by rw [hfr' rOut (by omega) (by omega), h.2.2.1], hCol2⟩)
        (fun _ _ => le_rfl)
    -- Step 3-4: inner loop over c = 0 .. numBC - 1
    have hInBody : DetSpec
        (.seq (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
          (.assign (base + 6) (.add (.var (base + 6)) (.const 1))))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 6)) (.var (base + 2)))).1.toBool = true)
        (fun e e' => InvIn e' ∧ VIn e' < VIn e)
        (fun _ => 220 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) := by
      intro e0 ⟨⟨hK0, hCls0, hCol0, c, hc, hC0, hO0⟩, hcnd0⟩
      have hclt : c < numBC := by
        rw [(evalExpr_eLt_nat e0 (base + 6) (base + 2) hC0 hK0.2.2.2.2.2.2.2.2.2).1] at hcnd0
        exact of_decide_eq_true hcnd0
      let MidC : (ℕ → Val) → Prop := fun e =>
        KeepBase e ∧ e (base + 3) = valOfNat k ∧ e (base + 5) = valOfList valOfColoredEdge colored ∧
        e (base + 6) = valOfNat c ∧
        e rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k ++ clsBlocksUpTo k (c + 1)).take M)
      have hCP : DetSpec (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
          (fun e => e = e0) (fun _ e₁ => MidC e₁)
          (fun _ => 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (2 * R + 4)) :=
        detSpec_weaken
          (progChunkPush_spec rM rH (base + 5) (base + 6) rOut (base + 8)
            (by omega) (by omega) (by omega) (by omega) (by omega)
            hOutM hOutH (by omega) (by omega) M h hh colored c (2 * R + 1)
            hcol_le_U (by omega) (allBlocksUpTo k ++ clsBlocksUpTo k c) (hblks_len k c))
          (fun _ hEq => by subst hEq; exact ⟨hK0.1, hK0.2.1, hCol0, hC0, hO0⟩)
          (fun e e₁ hEq hO1 hfr => by
            subst hEq
            have hfr' := frame_of_mods_Ico
              (progChunkPush_mods rM rH (base + 5) (base + 6) rOut (base + 8)) hfr
            dsimp only [MidC]
            rw [hcls_succ k c, ← List.append_assoc]
            exact ⟨⟨by rw [hfr' rM hOutM.symm (by omega), hK0.1],
              by rw [hfr' rH hOutH.symm (by omega), hK0.2.1],
              by rw [hfr' rA hOutA.symm (by omega), hK0.2.2.1],
              by rw [hfr' rR hOutR.symm (by omega), hK0.2.2.2.1],
              by rw [hfr' rB hOutB.symm (by omega), hK0.2.2.2.2.1],
              by rw [hfr' rPts hOutPts.symm (by omega), hK0.2.2.2.2.2.1],
              by rw [hfr' rCols hOutCols.symm (by omega), hK0.2.2.2.2.2.2.1],
              by rw [hfr' base (by omega) (by omega), hK0.2.2.2.2.2.2.2.1],
              by rw [hfr' (base + 1) (by omega) (by omega), hK0.2.2.2.2.2.2.2.2.1],
              by rw [hfr' (base + 2) (by omega) (by omega), hK0.2.2.2.2.2.2.2.2.2]⟩,
              by rw [hfr' (base + 3) (by omega) (by omega), hCls0],
              by rw [hfr' (base + 5) (by omega) (by omega), hCol0],
              by rw [hfr' (base + 6) (by omega) (by omega), hC0], hO1⟩)
          (fun _ _ => le_rfl)
      have hIncC : DetSpec (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))
          MidC (fun _ e' => InvIn e' ∧ VIn e' < VIn e0) (fun _ => 4 * (R + 2) + 8) := by
        refine detSpec_weaken (detSpec_assign (base + 6) (.add (.var (base + 6)) (.const 1)) MidC)
          (fun _ h => h) ?_ ?_
        · rintro e e' ⟨hK1, hCls1, hCol1, hC1, hO1⟩ rfl _
          rw [evalExpr_add_one e (base + 6) hC1]
          refine ⟨⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 6), hK1.1],
            by simp [envSet_ne _ (by omega : rH ≠ base + 6), hK1.2.1],
            by simp [envSet_ne _ (by omega : rA ≠ base + 6), hK1.2.2.1],
            by simp [envSet_ne _ (by omega : rR ≠ base + 6), hK1.2.2.2.1],
            by simp [envSet_ne _ (by omega : rB ≠ base + 6), hK1.2.2.2.2.1],
            by simp [envSet_ne _ (by omega : rPts ≠ base + 6), hK1.2.2.2.2.2.1],
            by simp [envSet_ne _ (by omega : rCols ≠ base + 6), hK1.2.2.2.2.2.2.1],
            by simp [hK1.2.2.2.2.2.2.2.1],
            by simp [hK1.2.2.2.2.2.2.2.2.1],
            by simp [hK1.2.2.2.2.2.2.2.2.2]⟩,
            by simp [hCls1],
            by simp [hCol1],
            c + 1, by omega, by simp,
            by simp [envSet_ne _ (by omega : rOut ≠ base + 6), hO1]⟩, ?_⟩
          simp only [VIn, envSet_self, hC0, natOfVal_valOfNat]; omega
        · rintro e ⟨_, _, _, hC1, _⟩
          rw [evalExpr_add_one e (base + 6) hC1]; simp only [bitLen_valOfNat]
          have : c.size ≤ 2 * R + 1 := le_trans (nat_size_mono' (by omega)) (nat_size_le_self' (2 * R + 1))
          omega
      have h12 := detSpec_seq_chain hCP hIncC
        (Post := fun _ e' => InvIn e' ∧ VIn e' < VIn e0)
        (B := fun _ => 220 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4)
        (fun _ _ _ _ _ hp _ => hp)
        (fun _ _ _ _ => by
          set Wc := (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4
          have hCL2 : (colored.length + 2) ^ 2 ≤ (R + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hCPBd : 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (2 * R + 4) ≤
              200 * Wc := by
            have hAlg1 : ∀ l m' h' r' : ℕ, 100 * l ^ 2 * m' * h' ^ 2 * r' * (2 * r') =
                200 * (m' * h' ^ 2 * (l ^ 2 * r' ^ 2)) := fun _ _ _ _ => by ring
            have hAlg2 : ∀ m' h' r' : ℕ, 200 * (m' * h' ^ 2 * (r' ^ 2 * r' ^ 2)) =
                200 * (m' * h' ^ 2 * r' ^ 4) := fun _ _ _ => by ring
            calc 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (2 * R + 4)
                = 100 * (colored.length + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) * (2 * (R + 2)) := by
                  rw [show 2 * R + 4 = 2 * (R + 2) by omega]
              _ = 200 * ((M + 2) * (h + 2) ^ 2 * ((colored.length + 2) ^ 2 * (R + 2) ^ 2)) :=
                  hAlg1 (colored.length + 2) (M + 2) (h + 2) (R + 2)
              _ ≤ 200 * ((M + 2) * (h + 2) ^ 2 * ((R + 2) ^ 2 * (R + 2) ^ 2)) :=
                  Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hCL2))
              _ = 200 * Wc := hAlg2 (M + 2) (h + 2) (R + 2)
          have hRem : 1 + (4 * (R + 2) + 8) ≤ 20 * Wc := by
            have hR1 : R + 2 ≤ (R + 2) ^ 4 := by
              simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 4)
            have hMh : 1 ≤ (M + 2) * (h + 2) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
            have hRle : R + 2 ≤ Wc := le_trans hR1 (Nat.le_mul_of_pos_left _ hMh)
            have hWc1 : 1 ≤ Wc := le_trans (by omega : 1 ≤ R + 2) hRle
            omega
          have h220 : 220 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4 = 220 * Wc := by
            dsimp only [Wc]; simp only [mul_assoc]
          omega)
      exact h12 e0 rfl
    have hInLoop := detSpec_while_uniform (eLt (.var (base + 6)) (.var (base + 2))) _ InvIn VIn
      (fun _ => 220 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4)
      (222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4)
      (10 * R + 22)
      hInBody
      (by
        rintro e ⟨hK1, _, _, c, hc, hC1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 6) (base + 2) hC1 hK1.2.2.2.2.2.2.2.2.2 hc
        have hsN : numBC.size ≤ 2 * R + 1 := le_trans (nat_size_mono' hnumBC_le) (nat_size_le_self' (2 * R + 1))
        have hG : 10 * R + 22 ≤ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) := by
          have hR1 : R + 2 ≤ (R + 2) ^ 4 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 4)
          have hMh : 8 ≤ (M + 2) * (h + 2) ^ 2 := by
            have hh4 : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
            have := Nat.mul_le_mul (by omega : 2 ≤ M + 2) hh4; omega
          have h1 : 8 * (R + 2) ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4 := Nat.mul_le_mul hMh hR1
          omega
        have h220 : 220 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4 = 220 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) := by
          simp only [mul_assoc]
        have h222 : 222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4 = 222 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) := by
          simp only [mul_assoc]
        omega)
      (by
        rintro e ⟨hK1, _, _, c, hc, hC1, _⟩ _
        have hguard := evalExpr_eLt_nat_cost_le e (base + 6) (base + 2) hC1 hK1.2.2.2.2.2.2.2.2.2 hc
        have hsN : numBC.size ≤ 2 * R + 1 := le_trans (nat_size_mono' hnumBC_le) (nat_size_le_self' (2 * R + 1))
        omega)
    -- Increment k after inner loop
    have hIncK : DetSpec (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))
        (fun e => InvIn e ∧ (evalExpr e (eLt (.var (base + 6)) (.var (base + 2)))).1.toBool = false)
        (fun _ e' => InvOut e' ∧ VOut e' < VOut env)
        (fun _ => 2 * (2 * a * C + 5 * a + 4) + 6) := by
      refine detSpec_weaken (detSpec_assign (base + 3) (.add (.var (base + 3)) (.const 1)) _)
        (fun _ _ => trivial) ?_ ?_
      · rintro e e' ⟨⟨hK1, hCls1, _, c, hc, hC1, hO1⟩, hcnd⟩ rfl _
        have hnlt : ¬ c < numBC := by
          rw [(evalExpr_eLt_nat e (base + 6) (base + 2) hC1 hK1.2.2.2.2.2.2.2.2.2).1] at hcnd
          exact of_decide_eq_false hcnd
        have hcEq : c = numBC := by omega
        subst hcEq
        rw [← hall_succ k] at hO1
        rw [evalExpr_add_one e (base + 3) hCls1]
        refine ⟨⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 3), hK1.1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 3), hK1.2.1],
          by simp [envSet_ne _ (by omega : rA ≠ base + 3), hK1.2.2.1],
          by simp [envSet_ne _ (by omega : rR ≠ base + 3), hK1.2.2.2.1],
          by simp [envSet_ne _ (by omega : rB ≠ base + 3), hK1.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : rPts ≠ base + 3), hK1.2.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : rCols ≠ base + 3), hK1.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.2.2]⟩,
          k + 1, by omega, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 3), hO1]⟩, ?_⟩
        simp only [VOut, envSet_self, hK, natOfVal_valOfNat]; omega
      · rintro e ⟨⟨_, hCls1, _, _, _, _, _⟩, _⟩
        rw [evalExpr_add_one e (base + 3) hCls1]; simp only [bitLen_valOfNat]
        have : k.size ≤ 2 * a * C + 5 * a + 2 := le_trans (nat_size_mono' hk) hsNumCls
        omega
    have h45 := detSpec_seq hInLoop hIncK
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun e => 1 + (VIn e * (222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) + (10 * R + 22)) +
        (2 * (2 * a * C + 5 * a + 4) + 6))
      (fun _ _ _ hm _ => hm) (fun _ _ _ _ _ hp _ _ => hp) (fun _ _ _ _ _ => le_rfl)
    have h345 := detSpec_seq (detSpec_assign (base + 6) (.const 0) M2) h45
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 500 * StepW)
      (by
        rintro e e₁ ⟨hK1, hCls1, hO1, hCol1⟩ rfl _
        rw [evalExpr_const_zero]
        exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 6), hK1.1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 6), hK1.2.1],
          by simp [envSet_ne _ (by omega : rA ≠ base + 6), hK1.2.2.1],
          by simp [envSet_ne _ (by omega : rR ≠ base + 6), hK1.2.2.2.1],
          by simp [envSet_ne _ (by omega : rB ≠ base + 6), hK1.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : rPts ≠ base + 6), hK1.2.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : rCols ≠ base + 6), hK1.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.2.1],
          by simp [hK1.2.2.2.2.2.2.2.2.2]⟩,
          by simp [hCls1],
          by simp [hCol1],
          0, Nat.zero_le numBC, by simp,
          by simp [envSet_ne _ (by omega : rOut ≠ base + 6), hO1, clsBlocksUpTo, clsBlocksUpToDef]⟩)
      (fun _ _ _ _ _ hp _ _ => hp)
      (by
        rintro e e₁ _ rfl _
        rw [evalExpr_const_zero]
        simp only [VIn, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
        have hLoopBd : numBC * (222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) ≤ 450 * StepW := by
          have h1 : numBC ≤ 2 * (R + 2) ^ 2 := by
            have : R + 2 ≤ (R + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 2)
            omega
          have h2 : 1 ≤ (a + 2) ^ 2 * (B + 2) * (C + 2) ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (Nat.pow_pos (by omega))
          calc numBC * (222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4)
              ≤ (2 * (R + 2) ^ 2) * (222 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 4) := Nat.mul_le_mul_right _ h1
            _ = 444 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * 1) :=
                alg_444 (M + 2) (h + 2) (R + 2)
            _ ≤ 444 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * ((a + 2) ^ 2 * (B + 2) * (C + 2) ^ 2)) :=
                Nat.mul_le_mul_left 444 (Nat.mul_le_mul_left _ h2)
            _ = 444 * StepW := by dsimp only [StepW]; ac_rfl
            _ ≤ 450 * StepW := by omega
        have hRem : 1 + 2 + (1 + (10 * R + 22) + (2 * (2 * a * C + 5 * a + 4) + 6)) ≤ 50 * StepW := by
          have hAC : 2 * a * C + 5 * a + 4 ≤ 3 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
            have ha1 : a + 2 ≤ (a + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ a + 2) (by decide : 1 ≤ 2)
            have hc1 : C + 2 ≤ (C + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ C + 2) (by decide : 1 ≤ 2)
            have hmul : (a + 2) * (C + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hc1
            have h4 : 4 * (a + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by
              have hC4 : 4 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ C + 2) 2; omega
              calc 4 * (a + 2) = (a + 2) * 4 := Nat.mul_comm 4 (a + 2)
                _ ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hC4
            have hlin : 2 * a * C + 5 * a + 4 ≤ 2 * ((a + 2) * (C + 2)) + 4 * (a + 2) := by nlinarith
            omega
          have hR1 : R + 2 ≤ (R + 2) ^ 6 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 6)
          have hT1 : (a + 2) ^ 2 * (C + 2) ^ 2 ≤ StepW := by
            have h1 : 1 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (by omega)
            calc (a + 2) ^ 2 * (C + 2) ^ 2 = (a + 2) ^ 2 * (C + 2) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (a + 2) ^ 2 * (C + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2)) :=
                  Nat.mul_le_mul_left _ h1
              _ = StepW := by dsimp only [StepW]; ac_rfl
          have hT2 : R + 2 ≤ StepW := by
            have h1 : 1 ≤ (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (B + 2) * (C + 2) ^ 2 :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
                (Nat.pow_pos (by omega))) (by omega)) (Nat.pow_pos (by omega))
            calc R + 2 ≤ (R + 2) ^ 6 := hR1
              _ = (R + 2) ^ 6 * 1 := (mul_one _).symm
              _ ≤ (R + 2) ^ 6 * ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (B + 2) * (C + 2) ^ 2) :=
                  Nat.mul_le_mul_left _ h1
              _ = StepW := by dsimp only [StepW]; ac_rfl
          omega
        omega)
    have h2345 := detSpec_seq_chain hGB h345
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 700 * StepW)
      (fun _ _ _ _ _ hp _ => hp)
      (fun _ _ _ _ => by
        have hES5 : (es.length + 2) ^ 5 ≤ (R + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        have hGBBd : 150 * (es.length + 2) ^ 5 * (R + 2) * (B + 2) ≤ 150 * StepW := by
          have h1 : 1 ≤ (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (C + 2) ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
              (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
          calc 150 * (es.length + 2) ^ 5 * (R + 2) * (B + 2)
              ≤ 150 * (R + 2) ^ 5 * (R + 2) * (B + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 150 hES5))
            _ = 150 * ((R + 2) ^ 6 * (B + 2) * 1) := by
                rw [mul_one, show (R + 2) ^ 6 = (R + 2) ^ 5 * (R + 2) from pow_succ (R + 2) 5]; ac_rfl
            _ ≤ 150 * ((R + 2) ^ 6 * (B + 2) * ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (C + 2) ^ 2)) :=
                Nat.mul_le_mul_left 150 (Nat.mul_le_mul_left _ h1)
            _ = 150 * StepW := by dsimp only [StepW]; ac_rfl
        have h1W : 1 ≤ StepW := hStepW_pos
        omega)
    have h12345 := detSpec_seq_chain hCE h2345
      (Post := fun _ e' => InvOut e' ∧ VOut e' < VOut env)
      (B := fun _ => 1100 * StepW)
      (fun _ _ _ _ _ hp _ => hp)
      (fun _ _ _ _ => by
        have hCEBd : 280 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 ≤ 280 * StepW := by
          have h1 : 1 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) * (B + 2) :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)) (by omega)
          calc 280 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2
              = 280 * ((a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 * 1) := by rw [mul_one]; ac_rfl
            _ ≤ 280 * ((a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) * (B + 2))) :=
                Nat.mul_le_mul_left 280 (Nat.mul_le_mul_left _ h1)
            _ = 280 * StepW := by
                dsimp only [StepW]
                rw [show (R + 2) ^ 6 = (R + 2) ^ 5 * (R + 2) from pow_succ (R + 2) 5]
                ac_rfl
        have h1W : 1 ≤ StepW := hStepW_pos
        omega)
    exact h12345 env rfl
  exact hOutBody

private lemma progAllBlocks_tail56 (C rM rH rA rR rB rPts rCols rOut base : ℕ)
    (hC : 0 < C)
    (hM : rM < base) (hH : rH < base) (hA : rA < base) (hR : rR < base) (hB : rB < base)
    (hPts : rPts < base) (hCols : rCols < base) (hOut : rOut < base)
    (hOutM : rOut ≠ rM) (hOutH : rOut ≠ rH) (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR)
    (hOutB : rOut ≠ rB) (hOutPts : rOut ≠ rPts) (hOutCols : rOut ≠ rCols)
    (M h a R B : ℕ) (hh : 0 < h) (hRCa : R ≤ C ^ a) :
    DetSpec
      (.seq (seqAssigns
          [(base + 1, .mul (.var (base + 1)) (.var base)),
           (base + 8, .div (.var rR) (.var rB)),
           (base + 8, .mul (.const 2) (.var (base + 8))),
           (base + 2, .add (.var (base + 8)) (.const 1)),
           (rOut, .emptyArr),
           (base + 3, .const 0)])
        (.while (eLt (.var (base + 3)) (.var (base + 1)))
          (.seq (progClassEdges C rA rR rPts rCols base (base + 3) (base + 4) (base + 8))
            (.seq (progGreedyBinColor rB (base + 4) (base + 5) (base + 8))
              (.seq (.assign (base + 6) (.const 0))
                (.seq (.while (eLt (.var (base + 6)) (.var (base + 2)))
                    (.seq (progChunkPush rM rH (base + 5) (base + 6) rOut (base + 8))
                      (.assign (base + 6) (.add (.var (base + 6)) (.const 1)))))
                  (.assign (base + 3) (.add (.var (base + 3)) (.const 1)))))))))
      (fun env =>
        (env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rA = valOfNat a ∧
         env rR = valOfNat R ∧ env rB = valOfNat B ∧
         env rPts = valOfPts C a R ∧ env rCols = valOfList valOfNat (greedyColorLeftList C a R)) ∧
        env base = valOfNat (24 ^ a) ∧ env (base + 1) = valOfNat ((2 * C) ^ a))
      (fun _ env' =>
        env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
      (fun _ => 1110 * ((2 * C) ^ a * 24 ^ a + 2) *
        ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2)) := by
  set numCls := (2 * C) ^ a * 24 ^ a
  set numBC := 2 * (R / B) + 1
  have hs24a : (24 ^ a).size ≤ 5 * a + 1 := by
    have h1 := nat_size_pow_le 24 a; have h24 : (24 : ℕ).size = 5 := by decide
    rw [h24] at h1; omega
  have hs2Ca : ((2 * C) ^ a).size ≤ 2 * a * C + 1 := by
    have h1 := nat_size_pow_le (2 * C) a
    have h2 : a * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul_left a (nat_size_le_self' (2 * C))
    have h3 : a * (2 * C) = 2 * a * C := by ac_rfl
    omega
  have hsNumCls : numCls.size ≤ 2 * a * C + 5 * a + 2 := by
    have := nat_size_mul_le' ((2 * C) ^ a) (24 ^ a)
    change ((2 * C) ^ a * 24 ^ a).size ≤ 2 * a * C + 5 * a + 2
    omega
  let allBlocksUpTo : ℕ → List (List (Fin R × Fin R)) := allBlocksUpToDef C a R B h
  have hall_full : allBlocksUpTo numCls = allBlocks C a R B h := rfl
  let KeepBase : (ℕ → Val) → Prop := fun e =>
    e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rA = valOfNat a ∧
    e rR = valOfNat R ∧ e rB = valOfNat B ∧
    e rPts = valOfPts C a R ∧ e rCols = valOfList valOfNat (greedyColorLeftList C a R) ∧
    e base = valOfNat (24 ^ a) ∧ e (base + 1) = valOfNat numCls ∧ e (base + 2) = valOfNat numBC
  let InvOut : (ℕ → Val) → Prop := fun env =>
    KeepBase env ∧ ∃ k ≤ numCls, env (base + 3) = valOfNat k ∧
      env rOut = valOfList (valOfList valOfEdge) ((allBlocksUpTo k).take M)
  let VOut : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env (base + 3)) with
    | some k => numCls - k
    | none => 0
  set StepW := (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2
  have hOutBody := progAllBlocks_body C rM rH rA rR rB rPts rCols rOut base hC
    hM hH hA hR hB hPts hCols hOut hOutM hOutH hOutA hOutR hOutB hOutPts hOutCols
    M h a R B hh hRCa
  have hGuardBd : 5 * (2 * a * C + 5 * a + 2) + 17 ≤ 2 * StepW := by
    have hAC : 5 * (2 * a * C + 5 * a + 2) + 17 ≤ 40 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
      have ha1 : a + 2 ≤ (a + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ a + 2) (by decide : 1 ≤ 2)
      have hc1 : C + 2 ≤ (C + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ C + 2) (by decide : 1 ≤ 2)
      have hmul : (a + 2) * (C + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hc1
      have h4 : 4 * (a + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by
        have hC4 : 4 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ C + 2) 2; omega
        calc 4 * (a + 2) = (a + 2) * 4 := Nat.mul_comm 4 (a + 2)
          _ ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hC4
      nlinarith only [hmul, h4]
    have hRest : 20 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) := by
      have hh4 : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
      have hR6 : 64 ≤ (R + 2) ^ 6 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ R + 2) 6; omega
      have h1 : 2 * 4 * 64 * 2 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hh4) hR6) (by omega)
      omega
    calc 5 * (2 * a * C + 5 * a + 2) + 17
        ≤ 40 * ((a + 2) ^ 2 * (C + 2) ^ 2) := hAC
      _ = 2 * ((a + 2) ^ 2 * (C + 2) ^ 2 * 20) := by rw [show (40 : ℕ) = 2 * 20 by rfl]; ac_rfl
      _ ≤ 2 * ((a + 2) ^ 2 * (C + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hRest)
      _ = 2 * StepW := by dsimp only [StepW]; ac_rfl
  have hOutLoop := detSpec_while_uniform (eLt (.var (base + 3)) (.var (base + 1))) _ InvOut VOut
    (fun _ => 1100 * StepW)
    (1102 * StepW)
    (5 * (2 * a * C + 5 * a + 2) + 17)
    hOutBody
    (by
      rintro env ⟨hKB, k, hk, hK, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 3) (base + 1) hK hKB.2.2.2.2.2.2.2.2.1 hk
      omega)
    (by
      rintro env ⟨hKB, k, hk, hK, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env (base + 3) (base + 1) hK hKB.2.2.2.2.2.2.2.2.1 hk
      omega)
  let PIn : (ℕ → Val) → Prop := fun env =>
    env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rA = valOfNat a ∧
    env rR = valOfNat R ∧ env rB = valOfNat B ∧
    env rPts = valOfPts C a R ∧ env rCols = valOfList valOfNat (greedyColorLeftList C a R)
  let P4 : (ℕ → Val) → Prop := fun env =>
    PIn env ∧ env base = valOfNat (24 ^ a) ∧ env (base + 1) = valOfNat ((2 * C) ^ a)
  set setupList : List (ℕ × Expr) :=
    [(base + 1, .mul (.var (base + 1)) (.var base)),
     (base + 8, .div (.var rR) (.var rB)),
     (base + 8, .mul (.const 2) (.var (base + 8))),
     (base + 2, .add (.var (base + 8)) (.const 1)),
     (rOut, .emptyArr),
     (base + 3, .const 0)]
  exact detSpec_seq (detSpec_seqAssigns setupList P4) hOutLoop
    (Post := fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
    (B := fun _ => 1110 * (numCls + 2) * StepW)
    (by
      rintro e e₁ ⟨hP, h24, h2C⟩ rfl _
      have hm1 := evalExpr_mul_nat e (base + 1) base h2C h24
      set u1 := envSet e (base + 1) (valOfNat numCls)
      have hd1 := evalExpr_div_nat u1 rR rB
        (by dsimp only [u1]; rw [envSet_ne _ (by omega : rR ≠ base + 1), hP.2.2.2.1])
        (by dsimp only [u1]; rw [envSet_ne _ (by omega : rB ≠ base + 1), hP.2.2.2.2.1])
      set u2 := envSet u1 (base + 8) (valOfNat (R / B))
      have hm2 := evalExpr_const_mul_nat u2 2 (base + 8) (by dsimp only [u2]; rw [envSet_self])
      rw [Nat.cast_ofNat] at hm2
      set u3 := envSet u2 (base + 8) (valOfNat (2 * (R / B)))
      have ha1 := evalExpr_add_one u3 (base + 8) (by dsimp only [u3]; rw [envSet_self])
      set u4 := envSet u3 (base + 2) (valOfNat numBC)
      simp only [setupList]
      rw [evalAssigns_cons_eq hm1, evalAssigns_cons_eq hd1, evalAssigns_cons_eq hm2,
        evalAssigns_cons_eq ha1, evalAssigns_cons_eq (evalExpr_emptyArr u4),
        evalAssigns_singleton_eq (evalExpr_const_zero _)]
      dsimp only [u4, u3, u2, u1]
      exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 3), envSet_ne _ hOutM.symm,
          envSet_ne _ (by omega : rM ≠ base + 2), envSet_ne _ (by omega : rM ≠ base + 8),
          envSet_ne _ (by omega : rM ≠ base + 1), hP.1],
        by simp [envSet_ne _ (by omega : rH ≠ base + 3), envSet_ne _ hOutH.symm,
          envSet_ne _ (by omega : rH ≠ base + 2), envSet_ne _ (by omega : rH ≠ base + 8),
          envSet_ne _ (by omega : rH ≠ base + 1), hP.2.1],
        by simp [envSet_ne _ (by omega : rA ≠ base + 3), envSet_ne _ hOutA.symm,
          envSet_ne _ (by omega : rA ≠ base + 2), envSet_ne _ (by omega : rA ≠ base + 8),
          envSet_ne _ (by omega : rA ≠ base + 1), hP.2.2.1],
        by simp [envSet_ne _ (by omega : rR ≠ base + 3), envSet_ne _ hOutR.symm,
          envSet_ne _ (by omega : rR ≠ base + 2), envSet_ne _ (by omega : rR ≠ base + 8),
          envSet_ne _ (by omega : rR ≠ base + 1), hP.2.2.2.1],
        by simp [envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ hOutB.symm,
          envSet_ne _ (by omega : rB ≠ base + 2), envSet_ne _ (by omega : rB ≠ base + 8),
          envSet_ne _ (by omega : rB ≠ base + 1), hP.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rPts ≠ base + 3), envSet_ne _ hOutPts.symm,
          envSet_ne _ (by omega : rPts ≠ base + 2), envSet_ne _ (by omega : rPts ≠ base + 8),
          envSet_ne _ (by omega : rPts ≠ base + 1), hP.2.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rCols ≠ base + 3), envSet_ne _ hOutCols.symm,
          envSet_ne _ (by omega : rCols ≠ base + 2), envSet_ne _ (by omega : rCols ≠ base + 8),
          envSet_ne _ (by omega : rCols ≠ base + 1), hP.2.2.2.2.2.2],
        by simp [envSet_ne _ (by omega : base ≠ rOut),
          h24],
        by simp [envSet_ne _ (by omega : base + 1 ≠ rOut)],
        by simp [envSet_ne _ (by omega : base + 2 ≠ rOut)]⟩,
        0, Nat.zero_le numCls, by simp,
        by simp [envSet_ne _ (by omega : rOut ≠ base + 3), allBlocksUpTo, allBlocksUpToDef, valOfList]⟩)
    (by
      rintro _ _ env₂ _ _ ⟨⟨hKB, k, hk, hK, hO⟩, hcnd⟩ _ _
      have hnlt : ¬ k < numCls := by
        rw [(evalExpr_eLt_nat env₂ (base + 3) (base + 1) hK hKB.2.2.2.2.2.2.2.2.1).1] at hcnd
        exact of_decide_eq_false hcnd
      have hkEq : k = numCls := by omega
      subst hkEq; rw [hO, hall_full])
    (by
      rintro e e₁ ⟨hP, h24, h2C⟩ rfl _
      have hm1 := evalExpr_mul_nat e (base + 1) base h2C h24
      set u1 := envSet e (base + 1) (valOfNat numCls)
      have hd1 := evalExpr_div_nat u1 rR rB
        (by dsimp only [u1]; rw [envSet_ne _ (by omega : rR ≠ base + 1), hP.2.2.2.1])
        (by dsimp only [u1]; rw [envSet_ne _ (by omega : rB ≠ base + 1), hP.2.2.2.2.1])
      set u2 := envSet u1 (base + 8) (valOfNat (R / B))
      have hm2 := evalExpr_const_mul_nat u2 2 (base + 8) (by dsimp only [u2]; rw [envSet_self])
      rw [Nat.cast_ofNat] at hm2
      set u3 := envSet u2 (base + 8) (valOfNat (2 * (R / B)))
      have ha1 := evalExpr_add_one u3 (base + 8) (by dsimp only [u3]; rw [envSet_self])
      set u4 := envSet u3 (base + 2) (valOfNat numBC)
      simp only [setupList]
      rw [evalAssigns_cons_eq hm1, evalAssigns_cons_eq hd1, evalAssigns_cons_eq hm2,
        evalAssigns_cons_eq ha1, evalAssigns_cons_eq (evalExpr_emptyArr u4),
        evalAssigns_singleton_eq (evalExpr_const_zero _)]
      simp only [VOut, envSet_self, natOfVal_valOfNat, Nat.sub_zero, bitLen_valOfNat]
      have h2sz : (2 : ℕ).size = 2 := by decide
      have hsR := nat_size_le_self' R
      have hsB := nat_size_le_self' B
      have hsRB : (R / B).size ≤ R := le_trans (nat_size_mono' (Nat.div_le_self R B)) hsR
      have hs2RB : (2 * (R / B)).size ≤ 2 * R := le_trans (nat_size_mono' (by have := Nat.div_le_self R B; omega)) (nat_size_le_self' (2 * R))
      rw [h2sz]
      have hM1 : (((2 * C) ^ a).size + 2) * ((24 ^ a).size + 2) ≤ (2 * a * C + 3) * (5 * a + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hM2 : (R.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hSetup : 1 + (5 + ((2 * a * C + 3) + (5 * a + 3) + (2 * a * C + 3) * (5 * a + 3)) +
          ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (4 + (R + 2) + 4 * (R + 2)) + (2 * (2 * R + 2) + 6) + 1 + 2) ≤
          6 * StepW := by
        have hAC : (2 * a * C + 3) + (5 * a + 3) + (2 * a * C + 3) * (5 * a + 3) ≤
            15 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
          have ha2 : 2 * a * C + 3 ≤ 2 * (a + 2) * (C + 2) := by nlinarith
          have ha5 : 5 * a + 3 ≤ 5 * (a + 2) := by omega
          have hmul : (2 * a * C + 3) * (5 * a + 3) ≤ (2 * (a + 2) * (C + 2)) * (5 * (a + 2)) :=
            Nat.mul_le_mul ha2 ha5
          have h10 : (2 * (a + 2) * (C + 2)) * (5 * (a + 2)) ≤ 10 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
            have : C + 2 ≤ (C + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ C + 2) (by decide : 1 ≤ 2)
            calc (2 * (a + 2) * (C + 2)) * (5 * (a + 2)) = 10 * ((a + 2) ^ 2 * (C + 2)) := by
                  rw [pow_two (a + 2), show (10 : ℕ) = 2 * 5 by rfl]; ac_rfl
              _ ≤ 10 * ((a + 2) ^ 2 * (C + 2) ^ 2) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ this)
          have hlin : (2 * a * C + 3) + (5 * a + 3) ≤ 5 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
            have ha1 : a + 2 ≤ (a + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ a + 2) (by decide : 1 ≤ 2)
            have hc1 : C + 2 ≤ (C + 2) ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ C + 2) (by decide : 1 ≤ 2)
            have hAC1 : (a + 2) * (C + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hc1
            have hA4 : 4 * (a + 2) ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := by
              have hC4 : 4 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ C + 2) 2; omega
              calc 4 * (a + 2) = (a + 2) * 4 := Nat.mul_comm 4 (a + 2)
                _ ≤ (a + 2) ^ 2 * (C + 2) ^ 2 := Nat.mul_le_mul ha1 hC4
            nlinarith only [hAC1, hA4]
          omega
        have hRB' : 1 + (5 + ((R + 2) + (B + 2) + (R + 2) * (B + 2)) + (4 + (R + 2) + 4 * (R + 2)) +
            (2 * (2 * R + 2) + 6) + 1 + 2) ≤ 10 * ((R + 2) ^ 6 * (B + 2)) := by
          have hR1 : R + 2 ≤ (R + 2) ^ 6 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 6)
          have hR6 : 64 ≤ (R + 2) ^ 6 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ R + 2) 6; omega
          have hB2 : 2 ≤ B + 2 := by omega
          have h1 : (R + 2) * (B + 2) ≤ (R + 2) ^ 6 * (B + 2) := Nat.mul_le_mul_right _ hR1
          have h2 : 2 * (R + 2) ≤ (R + 2) ^ 6 * (B + 2) := by
            calc 2 * (R + 2) = (R + 2) * 2 := Nat.mul_comm 2 (R + 2)
              _ ≤ (R + 2) ^ 6 * (B + 2) := Nat.mul_le_mul hR1 hB2
          have h3 : 64 * (B + 2) ≤ (R + 2) ^ 6 * (B + 2) := Nat.mul_le_mul_right _ hR6
          omega
        have hT1 : 15 * ((a + 2) ^ 2 * (C + 2) ^ 2) ≤ 3 * StepW := by
          have hRest : 5 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) := by
            have hh4 : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
            have hR6 : 1 ≤ (R + 2) ^ 6 := Nat.pow_pos (by omega)
            have : 2 * 4 * 1 * 2 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hh4) hR6) (by omega)
            omega
          calc 15 * ((a + 2) ^ 2 * (C + 2) ^ 2) = 3 * ((a + 2) ^ 2 * (C + 2) ^ 2 * 5) := by
                rw [show (15 : ℕ) = 3 * 5 by rfl]; ac_rfl
            _ ≤ 3 * ((a + 2) ^ 2 * (C + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2))) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hRest)
            _ = 3 * StepW := by dsimp only [StepW]; ac_rfl
        have hT2 : 10 * ((R + 2) ^ 6 * (B + 2)) ≤ 3 * StepW := by
          have hRest : 4 ≤ (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (C + 2) ^ 2 := by
            have ha4 : 4 ≤ (a + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2; omega
            have hh4 : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
            have hc4 : 4 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ C + 2) 2; omega
            have : 4 * 2 * 4 * 4 ≤ (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (C + 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha4 (by omega)) hh4) hc4
            omega
          calc 10 * ((R + 2) ^ 6 * (B + 2)) ≤ 12 * ((R + 2) ^ 6 * (B + 2)) := by omega
            _ = 3 * ((R + 2) ^ 6 * (B + 2) * 4) := by rw [show (12 : ℕ) = 3 * 4 by rfl]; ac_rfl
            _ ≤ 3 * ((R + 2) ^ 6 * (B + 2) * ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (C + 2) ^ 2)) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hRest)
            _ = 3 * StepW := by dsimp only [StepW]; ac_rfl
        omega
      have hLoopBd : numCls * (1102 * StepW) + 8 * StepW ≤ 1110 * (numCls + 2) * StepW := by
        have h1 : numCls * (1102 * StepW) ≤ (numCls + 2) * (1102 * StepW) := Nat.mul_le_mul_right _ (by omega)
        have h2 : 8 * StepW ≤ 8 * ((numCls + 2) * StepW) := Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ (by omega))
        have h3 : (numCls + 2) * (1102 * StepW) = 1102 * ((numCls + 2) * StepW) := mul_left_comm _ _ _
        have h4 : 1110 * (numCls + 2) * StepW = 1110 * ((numCls + 2) * StepW) := mul_assoc _ _ _
        omega
      linarith only [hs2Ca, hs24a, hsR, hsB, hsRB, hs2RB, hM1, hM2, hSetup, hGuardBd, hLoopBd])

theorem progAllBlocks_spec (C rM rH rA rR rB rPts rCols rOut base : ℕ)
    (hC : 0 < C)
    (hM : rM < base) (hH : rH < base) (hA : rA < base) (hR : rR < base) (hB : rB < base)
    (hPts : rPts < base) (hCols : rCols < base) (hOut : rOut < base)
    (hOutM : rOut ≠ rM) (hOutH : rOut ≠ rH) (hOutA : rOut ≠ rA) (hOutR : rOut ≠ rR)
    (hOutB : rOut ≠ rB) (hOutPts : rOut ≠ rPts) (hOutCols : rOut ≠ rCols)
    (M h a R B : ℕ) (hh : 0 < h) (hRCa : R ≤ C ^ a) :
    DetSpec (progAllBlocks C rM rH rA rR rB rPts rCols rOut base)
      (fun env =>
        env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rA = valOfNat a ∧
        env rR = valOfNat R ∧ env rB = valOfNat B ∧
        env rPts = valOfPts C a R ∧ env rCols = valOfList valOfNat (greedyColorLeftList C a R))
      (fun _ env' =>
        env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
      (fun _ => 1200 * ((2 * C) ^ a * 24 ^ a + 2) * (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 *
        (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2) := by
  set numCls := (2 * C) ^ a * 24 ^ a
  set StepW := (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2
  have hStepW_pos : 1 ≤ StepW :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (by omega)) (Nat.pow_pos (by omega))
  -- Setup chain: 24^a, (2*C)^a, numCls, numBC, rOut := [], cls := 0
  let PIn : (ℕ → Val) → Prop := fun env =>
    env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rA = valOfNat a ∧
    env rR = valOfNat R ∧ env rB = valOfNat B ∧
    env rPts = valOfPts C a R ∧ env rCols = valOfList valOfNat (greedyColorLeftList C a R)
  let P1 : (ℕ → Val) → Prop := fun env => PIn env ∧ env (base + 8) = valOfNat 24
  let P2 : (ℕ → Val) → Prop := fun env => PIn env ∧ env base = valOfNat (24 ^ a)
  let P3 : (ℕ → Val) → Prop := fun env =>
    PIn env ∧ env base = valOfNat (24 ^ a) ∧ env (base + 8) = valOfNat (2 * C)
  let P4 : (ℕ → Val) → Prop := fun env =>
    PIn env ∧ env base = valOfNat (24 ^ a) ∧ env (base + 1) = valOfNat ((2 * C) ^ a)
  have hS1 : DetSpec (.assign (base + 8) (.const 24)) PIn (fun _ e' => P1 e') (fun _ => 7) := by
    refine detSpec_weaken (detSpec_assign (base + 8) (.const 24) PIn) (fun _ h => h) ?_ ?_
    · rintro e e' h rfl _
      have hc24 := evalExpr_const_nat e 24
      rw [Nat.cast_ofNat] at hc24
      rw [hc24]
      exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 8), h.1],
        by simp [envSet_ne _ (by omega : rH ≠ base + 8), h.2.1],
        by simp [envSet_ne _ (by omega : rA ≠ base + 8), h.2.2.1],
        by simp [envSet_ne _ (by omega : rR ≠ base + 8), h.2.2.2.1],
        by simp [envSet_ne _ (by omega : rB ≠ base + 8), h.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rPts ≠ base + 8), h.2.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rCols ≠ base + 8), h.2.2.2.2.2.2]⟩, by simp⟩
    · rintro e _
      have hc24 := evalExpr_const_nat e 24
      rw [Nat.cast_ofNat] at hc24
      rw [hc24]
      dsimp only
      decide
  have hS2 : DetSpec (progPowReg (base + 8) rA base (base + 9)) P1 (fun _ e' => P2 e')
      (fun _ => (a + 1) * (4 * (a * (24 : ℕ).size + 4) * ((24 : ℕ).size + 3) + 8 * a.size + 40)) :=
    detSpec_weaken
      (progPowReg_spec (base + 8) rA base (base + 9) (by omega) (by omega) (by omega)
        (by omega) (by omega) 24 a)
      (fun _ h => ⟨h.2, h.1.2.2.1⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_Ico (progPowReg_mods (base + 8) rA base (base + 9)) hfr
        exact ⟨⟨by rw [hfr' rM (by omega) (by omega), h.1.1],
          by rw [hfr' rH (by omega) (by omega), h.1.2.1],
          by rw [hfr' rA (by omega) (by omega), h.1.2.2.1],
          by rw [hfr' rR (by omega) (by omega), h.1.2.2.2.1],
          by rw [hfr' rB (by omega) (by omega), h.1.2.2.2.2.1],
          by rw [hfr' rPts (by omega) (by omega), h.1.2.2.2.2.2.1],
          by rw [hfr' rCols (by omega) (by omega), h.1.2.2.2.2.2.2]⟩, hO⟩)
      (fun _ _ => le_rfl)
  have hS3 : DetSpec (.assign (base + 8) (.const ((2 * C : ℕ) : ℤ))) P2 (fun _ e' => P3 e')
      (fun _ => 2 * C + 2) := by
    refine detSpec_weaken (detSpec_assign (base + 8) (.const ((2 * C : ℕ) : ℤ)) P2) (fun _ h => h) ?_ ?_
    · rintro e e' ⟨h, hP⟩ rfl _
      rw [evalExpr_const_nat e (2 * C)]
      exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 8), h.1],
        by simp [envSet_ne _ (by omega : rH ≠ base + 8), h.2.1],
        by simp [envSet_ne _ (by omega : rA ≠ base + 8), h.2.2.1],
        by simp [envSet_ne _ (by omega : rR ≠ base + 8), h.2.2.2.1],
        by simp [envSet_ne _ (by omega : rB ≠ base + 8), h.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rPts ≠ base + 8), h.2.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rCols ≠ base + 8), h.2.2.2.2.2.2]⟩,
        by simp [hP], by simp⟩
    · rintro e _; rw [evalExpr_const_nat e (2 * C)]; dsimp only
      have := nat_size_le_self' (2 * C); omega
  have hS4 : DetSpec (progPowReg (base + 8) rA (base + 1) (base + 9)) P3 (fun _ e' => P4 e')
      (fun _ => (a + 1) * (4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) + 8 * a.size + 40)) :=
    detSpec_weaken
      (progPowReg_spec (base + 8) rA (base + 1) (base + 9) (by omega) (by omega) (by omega)
        (by omega) (by omega) (2 * C) a)
      (fun _ h => ⟨h.2.2, h.1.2.2.1⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_Ico (progPowReg_mods (base + 8) rA (base + 1) (base + 9)) hfr
        exact ⟨⟨by rw [hfr' rM (by omega) (by omega), h.1.1],
          by rw [hfr' rH (by omega) (by omega), h.1.2.1],
          by rw [hfr' rA (by omega) (by omega), h.1.2.2.1],
          by rw [hfr' rR (by omega) (by omega), h.1.2.2.2.1],
          by rw [hfr' rB (by omega) (by omega), h.1.2.2.2.2.1],
          by rw [hfr' rPts (by omega) (by omega), h.1.2.2.2.2.2.1],
          by rw [hfr' rCols (by omega) (by omega), h.1.2.2.2.2.2.2]⟩,
          by rw [hfr' base (by omega) (by omega), h.2.1], hO⟩)
      (fun _ _ => le_rfl)
  have hS56 : DetSpec _ P4
      (fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
      (fun _ => 1110 * (numCls + 2) * StepW) :=
    progAllBlocks_tail56 C rM rH rA rR rB rPts rCols rOut base hC
      hM hH hA hR hB hPts hCols hOut hOutM hOutH hOutA hOutR hOutB hOutPts hOutCols
      M h a R B hh hRCa
  have hS456 := detSpec_seq_chain hS4 hS56
    (Post := fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
    (B := fun _ => 1150 * (numCls + 2) * StepW)
    (fun _ _ _ _ _ hp _ => hp)
    (fun _ _ _ _ => by
      have hs2C := nat_size_le_self' (2 * C)
      have hsa := nat_size_le_self' a
      have hP4 : (a + 1) * (4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) + 8 * a.size + 40) ≤
          20 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by
        have h1 : a * (2 * C).size + 4 ≤ 2 * (a + 2) * (C + 2) := by
          have : a * (2 * C).size ≤ a * (2 * C) := Nat.mul_le_mul_left a hs2C
          have : a * (2 * C) + 4 ≤ 2 * (a + 2) * (C + 2) := by nlinarith
          omega
        have h2 : (2 * C).size + 3 ≤ 2 * (C + 2) := by omega
        have h3 : (a * (2 * C).size + 4) * ((2 * C).size + 3) ≤ 4 * (a + 2) * (C + 2) ^ 2 := by
          calc (a * (2 * C).size + 4) * ((2 * C).size + 3)
              ≤ (2 * (a + 2) * (C + 2)) * (2 * (C + 2)) := Nat.mul_le_mul h1 h2
            _ = 4 * (a + 2) * (C + 2) ^ 2 := by rw [pow_two, show (4 : ℕ) = 2 * 2 by rfl]; ac_rfl
        have h4 : 4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) + 8 * a.size + 40 ≤
            20 * ((a + 2) * (C + 2) ^ 2) := by
          have h16 : 4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) ≤ 16 * ((a + 2) * (C + 2) ^ 2) := by
            have := Nat.mul_le_mul_left 4 h3
            have h4eq : 4 * (4 * (a + 2) * (C + 2) ^ 2) = 16 * ((a + 2) * (C + 2) ^ 2) := by
              rw [show (16 : ℕ) = 4 * 4 by rfl]; ac_rfl
            have h4eq2 : 4 * ((a * (2 * C).size + 4) * ((2 * C).size + 3)) =
                4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) := (mul_assoc _ _ _).symm
            omega
          have hRem' : 8 * a + 40 ≤ 4 * ((a + 2) * (C + 2) ^ 2) := by
            have hC9 : 9 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 3 ≤ C + 2) 2; omega
            have : (a + 2) * 9 ≤ (a + 2) * (C + 2) ^ 2 := Nat.mul_le_mul_left _ hC9
            omega
          omega
        calc (a + 1) * (4 * (a * (2 * C).size + 4) * ((2 * C).size + 3) + 8 * a.size + 40)
            ≤ (a + 2) * (20 * ((a + 2) * (C + 2) ^ 2)) := Nat.mul_le_mul (by omega) h4
          _ = 20 * ((a + 2) ^ 2 * (C + 2) ^ 2) := by rw [pow_two (a + 2)]; ac_rfl
      have hT : 20 * ((a + 2) ^ 2 * (C + 2) ^ 2) ≤ 20 * ((numCls + 2) * StepW) := by
        have hRest : 1 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (by omega)
        have hStep : (a + 2) ^ 2 * (C + 2) ^ 2 ≤ StepW := by
          calc (a + 2) ^ 2 * (C + 2) ^ 2 = (a + 2) ^ 2 * (C + 2) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (a + 2) ^ 2 * (C + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2)) :=
                Nat.mul_le_mul_left _ hRest
            _ = StepW := by dsimp only [StepW]; ac_rfl
        exact Nat.mul_le_mul_left 20 (le_trans hStep (Nat.le_mul_of_pos_left _ (by omega)))
      have h1U : 1 ≤ (numCls + 2) * StepW := le_trans hStepW_pos (Nat.le_mul_of_pos_left _ (by omega))
      have h1110 : 1110 * (numCls + 2) * StepW = 1110 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      have h1150 : 1150 * (numCls + 2) * StepW = 1150 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      omega)
  have hS3456 := detSpec_seq_chain hS3 hS456
    (Post := fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
    (B := fun _ => 1160 * (numCls + 2) * StepW)
    (fun _ _ _ _ _ hp _ => hp)
    (fun _ _ _ _ => by
      have hC1 : 2 * C + 3 ≤ (C + 2) ^ 2 := by nlinarith
      have hStep : (C + 2) ^ 2 ≤ StepW := by
        have h1 : 1 ≤ (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
            (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (by omega)
        calc (C + 2) ^ 2 = (C + 2) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (C + 2) ^ 2 * ((a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2)) :=
              Nat.mul_le_mul_left _ h1
          _ = StepW := by dsimp only [StepW]; ac_rfl
      have hT : (C + 2) ^ 2 ≤ (numCls + 2) * StepW := le_trans hStep (Nat.le_mul_of_pos_left _ (by omega))
      have h1150 : 1150 * (numCls + 2) * StepW = 1150 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      have h1160 : 1160 * (numCls + 2) * StepW = 1160 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      omega)
  have hS23456 := detSpec_seq_chain hS2 hS3456
    (Post := fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
    (B := fun _ => 1190 * (numCls + 2) * StepW)
    (fun _ _ _ _ _ hp _ => hp)
    (fun _ _ _ _ => by
      have h24 : (24 : ℕ).size = 5 := by decide
      have hsa := nat_size_le_self' a
      rw [h24]
      have hP2 : 1 + (a + 1) * (4 * (a * 5 + 4) * (5 + 3) + 8 * a.size + 40) ≤ 200 * (a + 2) ^ 2 := by
        have : 1 + (a + 1) * (4 * (a * 5 + 4) * (5 + 3) + 8 * a + 40) ≤ 200 * (a + 2) ^ 2 := by nlinarith
        have hmul : (a + 1) * (4 * (a * 5 + 4) * (5 + 3) + 8 * a.size + 40) ≤
            (a + 1) * (4 * (a * 5 + 4) * (5 + 3) + 8 * a + 40) := Nat.mul_le_mul_left _ (by omega)
        omega
      have hRest : 10 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2 := by
        have hh4 : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
        have hR6 : 1 ≤ (R + 2) ^ 6 := Nat.pow_pos (by omega)
        have hc4 : 4 ≤ (C + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ C + 2) 2; omega
        have : 2 * 4 * 1 * 2 * 4 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hh4) hR6) (by omega)) hc4
        omega
      have hT : 200 * (a + 2) ^ 2 ≤ 20 * ((numCls + 2) * StepW) := by
        have hStep : 10 * (a + 2) ^ 2 ≤ StepW := by
          calc 10 * (a + 2) ^ 2 = (a + 2) ^ 2 * 10 := Nat.mul_comm 10 _
            _ ≤ (a + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2) :=
                Nat.mul_le_mul_left _ hRest
            _ = StepW := by dsimp only [StepW]; ac_rfl
        have hS2' : 200 * (a + 2) ^ 2 ≤ 20 * StepW := by omega
        exact le_trans hS2' (Nat.mul_le_mul_left 20 (Nat.le_mul_of_pos_left _ (by omega)))
      have h1160 : 1160 * (numCls + 2) * StepW = 1160 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      have h1190 : 1190 * (numCls + 2) * StepW = 1190 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      rw [h1160, h1190]
      exact le_trans (Nat.add_le_add_right (le_trans hP2 hT) _) (by
        calc 20 * ((numCls + 2) * StepW) + 1160 * ((numCls + 2) * StepW)
            = 1180 * ((numCls + 2) * StepW) := (add_mul 20 1160 _).symm
          _ ≤ 1190 * ((numCls + 2) * StepW) := Nat.mul_le_mul_right _ (by decide)))
  exact detSpec_seq_chain hS1 hS23456
    (Post := fun _ env' => env' rOut = valOfList (valOfList valOfEdge) ((allBlocks C a R B h).take M))
    (B := fun _ => 1200 * ((2 * C) ^ a * 24 ^ a + 2) * (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 *
      (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2)
    (fun _ _ _ _ _ hp _ => hp)
    (fun _ _ _ _ => by
      have h1U : 1 ≤ (numCls + 2) * StepW := le_trans hStepW_pos (Nat.le_mul_of_pos_left _ (by omega))
      have h1190 : 1190 * (numCls + 2) * StepW = 1190 * ((numCls + 2) * StepW) := mul_assoc _ _ _
      have h1200 : 1200 * ((2 * C) ^ a * 24 ^ a + 2) * (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 *
          (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2 = 1200 * ((numCls + 2) * StepW) := by
        dsimp only [numCls, StepW]; ac_rfl
      rw [h1190, h1200]
      calc 1 + 7 + 1190 * ((numCls + 2) * StepW)
          ≤ 8 * ((numCls + 2) * StepW) + 1190 * ((numCls + 2) * StepW) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_right 8 h1U) _
        _ = 1198 * ((numCls + 2) * StepW) := (add_mul 8 1190 _).symm
        _ ≤ 1200 * ((numCls + 2) * StepW) := Nat.mul_le_mul_right _ (by decide))

end PackingProgs

/-! ## Section 7: Routing assembly, `progBuildPackedBank`, and unconditional Lemma 6.2 theorems -/

section FullBankCompiler

lemma valOfList_take_ofFn_succ {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α)
    {i : ℕ} (hi : i < n) :
    ((List.ofFn f).take i).map enc ++ [enc (f ⟨i, hi⟩)] =
      ((List.ofFn f).take (i + 1)).map enc := by
  have hi' : i < (List.ofFn f).length := by simp [hi]
  rw [List.take_succ_eq_append_getElem hi', List.getElem_ofFn, List.map_append, List.map_singleton]

lemma valOfList_take_ofFn_full {α : Type*} {n : ℕ} (enc : α → Val) (f : Fin n → α) :
    valOfList enc ((List.ofFn f).take n) = valOfFinVec enc f := by
  simp [valOfFinVec, valOfList]

lemma frame_of_mods_finset4 {P : DetProg} {r1 r2 r3 r4 base W : ℕ}
    (hmods : P.mods ⊆ insert r1 (insert r2 (insert r3 (insert r4 (Finset.Ico base (base + W))))))
    {env env' : ℕ → Val} (hfr : ∀ r ∉ P.mods, env' r = env r)
    (r : ℕ) (h1 : r ≠ r1) (h2 : r ≠ r2) (h3 : r ≠ r3) (h4 : r ≠ r4) (hb : r < base) :
    env' r = env r :=
  hfr r fun hm => by
    have h := hmods hm
    simp only [Finset.mem_insert, Finset.mem_Ico] at h
    omega

/-- Extract `ellL, ellR : Fin h → Fin R` and bin indices `fL, fR : Fin h → Fin (2 ^ k)`
from a single matching row `row : Fin h → Fin R × Fin R`.
Modifies `rEllL, rEllR, rFL, rFR` and `base .. base + 4`. -/
def progExtractRow (rH rB rRow rEllL rEllR rFL rFR base : ℕ) : DetProg :=
  .seq (seqAssigns [(rEllL, .emptyArr), (rEllR, .emptyArr), (rFL, .emptyArr), (rFR, .emptyArr),
                    (base, .const 0)])
    (.while (eLt (.var base) (.var rH))
      (seqAssigns
        [(base + 1, .get (.var rRow) (.var base)),
         (base + 2, .get (.var (base + 1)) (.const 0)),
         (base + 3, .get (.var (base + 1)) (.const 1)),
         (rEllL, .push (.var rEllL) (.var (base + 2))),
         (rEllR, .push (.var rEllR) (.var (base + 3))),
         (base + 4, .mod (.var (base + 2)) (.var rB)),
         (rFL, .push (.var rFL) (.var (base + 4))),
         (base + 4, .mod (.var (base + 3)) (.var rB)),
         (rFR, .push (.var rFR) (.var (base + 4))),
         (base, .add (.var base) (.const 1))]))

lemma progExtractRow_mods (rH rB rRow rEllL rEllR rFL rFR base : ℕ) :
    (progExtractRow rH rB rRow rEllL rEllR rFL rFR base).mods ⊆
      insert rEllL (insert rEllR (insert rFL (insert rFR (Finset.Ico base (base + 5))))) := by
  intro r hr
  simp only [progExtractRow, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  omega

theorem progExtractRow_spec (rH rB rRow rEllL rEllR rFL rFR base : ℕ)
    (hH : rH < base) (hB : rB < base) (hRow : rRow < base)
    (hEL : rEllL < base) (hER : rEllR < base) (hFL : rFL < base) (hFR : rFR < base)
    (hELH : rEllL ≠ rH) (hELB : rEllL ≠ rB) (hELRow : rEllL ≠ rRow)
    (hERH : rEllR ≠ rH) (hERB : rEllR ≠ rB) (hERRow : rEllR ≠ rRow)
    (hFLH : rFL ≠ rH) (hFLB : rFL ≠ rB) (hFLRow : rFL ≠ rRow)
    (hFRH : rFR ≠ rH) (hFRB : rFR ≠ rB) (hFRRow : rFR ≠ rRow)
    (hEL_ER : rEllL ≠ rEllR) (hEL_FL : rEllL ≠ rFL) (hEL_FR : rEllL ≠ rFR)
    (hER_FL : rEllR ≠ rFL) (hER_FR : rEllR ≠ rFR) (hFL_FR : rFL ≠ rFR)
    {R h k : ℕ} (row : Fin h → Fin R × Fin R) :
    DetSpec (progExtractRow rH rB rRow rEllL rEllR rFL rFR base)
      (fun env =>
        env rH = valOfNat h ∧ env rB = valOfNat (2 ^ k) ∧ env rRow = valOfFinVec valOfEdge row)
      (fun _ env' =>
        env' rEllL = valOfFinNat (fun j => (row j).1) ∧
        env' rEllR = valOfFinNat (fun j => (row j).2) ∧
        env' rFL = valOfFinNat (fun j => ⟨(row j).1.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) ∧
        env' rFR = valOfFinNat (fun j => ⟨(row j).2.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩))
      (fun _ => 50 * (h + 2) ^ 2 * (R + 2) * (2 ^ k + 2)) := by
  set B := 2 ^ k
  let ellL : Fin h → Fin R := fun j => (row j).1
  let ellR : Fin h → Fin R := fun j => (row j).2
  let fL : Fin h → Fin B := fun j => ⟨(row j).1.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  let fR : Fin h → Fin B := fun j => ⟨(row j).2.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  have hbl_row : (valOfFinVec valOfEdge row).bitLen ≤ 1 + h * (2 * R + 8) := by
    have h1 := bitLen_valOfFinVec_le (enc := valOfEdge) (f := row) (B := 2 * R + 7)
      (fun j => le_trans (bitLen_valOfEdge_le (row j)) (by have := nat_size_le_self' R; omega))
    simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h1
  have hbl_finPref : ∀ {n M : ℕ} (g : Fin n → Fin M) (i : ℕ), i ≤ n →
      (valOfList (fun x : Fin M => valOfNat x.1) ((List.ofFn g).take i)).bitLen ≤ 1 + n * (M + 3) := by
    intro n M g i hi
    have h1 := bitLen_valOfList_le (enc := fun x : Fin M => valOfNat x.1) (xs := (List.ofFn g).take i)
      (B := M + 2) (fun x _ => by
        simp only [bitLen_valOfNat]; have := le_trans (nat_size_mono' (le_of_lt x.2)) (nat_size_le_self' M); omega)
    have hlen : ((List.ofFn g).take i).length ≤ n := by simp
    have h2 : ((List.ofFn g).take i).length * (1 + (M + 2)) ≤ n * (M + 3) := Nat.mul_le_mul hlen (by omega)
    omega
  set Inv : (ℕ → Val) → Prop := fun env =>
    env rH = valOfNat h ∧ env rB = valOfNat B ∧ env rRow = valOfFinVec valOfEdge row ∧
    ∃ j ≤ h, env base = valOfNat j ∧
      env rEllL = valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellL).take j) ∧
      env rEllR = valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellR).take j) ∧
      env rFL = valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fL).take j) ∧
      env rFR = valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fR).take j)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some j => h - j
    | none => 0
  set bodyList : List (ℕ × Expr) :=
    [(base + 1, .get (.var rRow) (.var base)),
     (base + 2, .get (.var (base + 1)) (.const 0)),
     (base + 3, .get (.var (base + 1)) (.const 1)),
     (rEllL, .push (.var rEllL) (.var (base + 2))),
     (rEllR, .push (.var rEllR) (.var (base + 3))),
     (base + 4, .mod (.var (base + 2)) (.var rB)),
     (rFL, .push (.var rFL) (.var (base + 4))),
     (base + 4, .mod (.var (base + 3)) (.var rB)),
     (rFR, .push (.var rFR) (.var (base + 4))),
     (base, .add (.var base) (.const 1))]
  have hStep : ∀ env j (hj : j < h),
      env rB = valOfNat B → env rRow = valOfFinVec valOfEdge row → env base = valOfNat j →
      env rEllL = valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellL).take j) →
      env rEllR = valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellR).take j) →
      env rFL = valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fL).take j) →
      env rFR = valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fR).take j) →
      let eCur := row ⟨j, hj⟩
      let u1 := envSet env (base + 1) (valOfEdge eCur)
      let u2 := envSet u1 (base + 2) (valOfNat eCur.1.1)
      let u3 := envSet u2 (base + 3) (valOfNat eCur.2.1)
      let u4 := envSet u3 rEllL (valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellL).take (j + 1)))
      let u5 := envSet u4 rEllR (valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellR).take (j + 1)))
      let u6 := envSet u5 (base + 4) (valOfNat (eCur.1.1 % B))
      let u7 := envSet u6 rFL (valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fL).take (j + 1)))
      let u8 := envSet u7 (base + 4) (valOfNat (eCur.2.1 % B))
      let u9 := envSet u8 rFR (valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fR).take (j + 1)))
      (evalAssigns env bodyList).1 = envSet u9 base (valOfNat (j + 1)) ∧
      (evalAssigns env bodyList).2 ≤ 40 * (h + 2) * (R + 2) * (B + 2) := by
    intro env j hj hLB hLRow hJ hEL1 hER1 hFL1 hFR1
    set eCur := row ⟨j, hj⟩
    have hg1 := evalExpr_get env rRow base (by rw [hLRow]; rfl) hJ
    rw [valOfFinVec_getD valOfEdge row j hj] at hg1
    change evalExpr env (.get (.var rRow) (.var base)) =
      (valOfEdge eCur, 2 * (valOfFinVec valOfEdge row).bitLen + 2 * (valOfNat j).bitLen) at hg1
    set u1 := envSet env (base + 1) (valOfEdge eCur)
    have hg2 := evalExpr_get_zero' u1 (base + 1) (by dsimp only [u1]; rw [envSet_self]; rfl)
    have hgetD2 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 0 (.int 0) = valOfNat eCur.1.1 := rfl
    rw [hgetD2] at hg2
    set u2 := envSet u1 (base + 2) (valOfNat eCur.1.1)
    have hg3 := evalExpr_get_one' u2 (base + 1)
      (by dsimp only [u2, u1]; rw [envSet_ne _ (by omega : base + 1 ≠ base + 2), envSet_self]; rfl)
    have hgetD3 : ([valOfNat eCur.1.1, valOfNat eCur.2.1]).getD 1 (.int 0) = valOfNat eCur.2.1 := rfl
    rw [hgetD3] at hg3
    set u3 := envSet u2 (base + 3) (valOfNat eCur.2.1)
    have hp1 := evalExpr_push_var u3 rEllL (base + 2) (v := valOfNat eCur.1.1)
      (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by omega : rEllL ≠ base + 3),
          envSet_ne _ (by omega : rEllL ≠ base + 2), envSet_ne _ (by omega : rEllL ≠ base + 1), hEL1, valOfList_eq_arr])
      (by dsimp only [u3, u2]; rw [envSet_ne _ (by omega : base + 2 ≠ base + 3), envSet_self])
    rw [valOfList_take_ofFn_succ (fun x : Fin R => valOfNat x.1) ellL hj, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp1
    set u4 := envSet u3 rEllL (valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellL).take (j + 1)))
    have hp2 := evalExpr_push_var u4 rEllR (base + 3) (v := valOfNat eCur.2.1)
      (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ hEL_ER.symm, envSet_ne _ (by omega : rEllR ≠ base + 3),
          envSet_ne _ (by omega : rEllR ≠ base + 2), envSet_ne _ (by omega : rEllR ≠ base + 1), hER1, valOfList_eq_arr])
      (by dsimp only [u4, u3]; rw [envSet_ne _ (by omega : base + 3 ≠ rEllL), envSet_self])
    rw [valOfList_take_ofFn_succ (fun x : Fin R => valOfNat x.1) ellR hj, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp2
    set u5 := envSet u4 rEllR (valOfList (fun x : Fin R => valOfNat x.1) ((List.ofFn ellR).take (j + 1)))
    have hm1 := evalExpr_mod_nat u5 (base + 2) rB
      (by dsimp only [u5, u4, u3, u2]; rw [envSet_ne _ (by omega : base + 2 ≠ rEllR),
          envSet_ne _ (by omega : base + 2 ≠ rEllL), envSet_ne _ (by omega : base + 2 ≠ base + 3), envSet_self])
      (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ hERB.symm, envSet_ne _ hELB.symm,
          envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ (by omega : rB ≠ base + 2),
          envSet_ne _ (by omega : rB ≠ base + 1), hLB])
    set u6 := envSet u5 (base + 4) (valOfNat (eCur.1.1 % B))
    have hp3 := evalExpr_push_var u6 rFL (base + 4) (v := valOfNat (eCur.1.1 % B))
      (by dsimp only [u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rFL ≠ base + 4),
          envSet_ne _ hER_FL.symm, envSet_ne _ hEL_FL.symm, envSet_ne _ (by omega : rFL ≠ base + 3),
          envSet_ne _ (by omega : rFL ≠ base + 2), envSet_ne _ (by omega : rFL ≠ base + 1), hFL1, valOfList_eq_arr])
      (by dsimp only [u6]; rw [envSet_self])
    rw [valOfList_take_ofFn_succ (fun x : Fin B => valOfNat x.1) fL hj, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp3
    set u7 := envSet u6 rFL (valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fL).take (j + 1)))
    have hm2 := evalExpr_mod_nat u7 (base + 3) rB
      (by dsimp only [u7, u6, u5, u4, u3]; rw [envSet_ne _ (by omega : base + 3 ≠ rFL),
          envSet_ne _ (by omega : base + 3 ≠ base + 4), envSet_ne _ (by omega : base + 3 ≠ rEllR),
          envSet_ne _ (by omega : base + 3 ≠ rEllL), envSet_self])
      (by dsimp only [u7, u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ hFLB.symm,
          envSet_ne _ (by omega : rB ≠ base + 4), envSet_ne _ hERB.symm, envSet_ne _ hELB.symm,
          envSet_ne _ (by omega : rB ≠ base + 3), envSet_ne _ (by omega : rB ≠ base + 2),
          envSet_ne _ (by omega : rB ≠ base + 1), hLB])
    set u8 := envSet u7 (base + 4) (valOfNat (eCur.2.1 % B))
    have hp4 := evalExpr_push_var u8 rFR (base + 4) (v := valOfNat (eCur.2.1 % B))
      (by dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : rFR ≠ base + 4),
          envSet_ne _ hFL_FR.symm, envSet_ne _ (by omega : rFR ≠ base + 4), envSet_ne _ hER_FR.symm,
          envSet_ne _ hEL_FR.symm, envSet_ne _ (by omega : rFR ≠ base + 3),
          envSet_ne _ (by omega : rFR ≠ base + 2), envSet_ne _ (by omega : rFR ≠ base + 1), hFR1, valOfList_eq_arr])
      (by dsimp only [u8]; rw [envSet_self])
    rw [valOfList_take_ofFn_succ (fun x : Fin B => valOfNat x.1) fR hj, ← valOfList_eq_arr, ← valOfList_eq_arr] at hp4
    set u9 := envSet u8 rFR (valOfList (fun x : Fin B => valOfNat x.1) ((List.ofFn fR).take (j + 1)))
    have ha1 := evalExpr_add_one u9 base
      (by dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by omega : base ≠ rFR),
          envSet_ne _ (by omega : base ≠ base + 4), envSet_ne _ (by omega : base ≠ rFL),
          envSet_ne _ (by omega : base ≠ base + 4), envSet_ne _ (by omega : base ≠ rEllR),
          envSet_ne _ (by omega : base ≠ rEllL), envSet_ne _ (by omega : base ≠ base + 3),
          envSet_ne _ (by omega : base ≠ base + 2), envSet_ne _ (by omega : base ≠ base + 1), hJ])
    simp only [bodyList]
    rw [evalAssigns_cons_eq hg1, evalAssigns_cons_eq hg2, evalAssigns_cons_eq hg3,
      evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2, evalAssigns_cons_eq hm1,
      evalAssigns_cons_eq hp3, evalAssigns_cons_eq hm2, evalAssigns_cons_eq hp4,
      evalAssigns_singleton_eq ha1]
    refine ⟨rfl, ?_⟩
    have hblE : (Val.arr [valOfNat eCur.1.1, valOfNat eCur.2.1]).bitLen ≤ 2 * R + 7 := by
      have := bitLen_valOfEdge_le eCur; have hsR := nat_size_le_self' R
      simpa [valOfEdge, valOfPair] using le_trans this (by omega)
    have hblEL := hbl_finPref ellL j (le_of_lt hj)
    have hblER := hbl_finPref ellR j (le_of_lt hj)
    have hblFL := hbl_finPref fL j (le_of_lt hj)
    have hblFR := hbl_finPref fR j (le_of_lt hj)
    have hsj : j.size ≤ h := le_trans (nat_size_mono' (le_of_lt hj)) (nat_size_le_self' h)
    have hsB : B.size ≤ B := nat_size_le_self' B
    have hs1 : eCur.1.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt eCur.1.2)) (nat_size_le_self' R)
    have hs2 : eCur.2.1.size ≤ R := le_trans (nat_size_mono' (le_of_lt eCur.2.2)) (nat_size_le_self' R)
    have hsm1 : (eCur.1.1 % B).size ≤ B :=
      le_trans (nat_size_mono' (le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)))) hsB
    have hsm2 : (eCur.2.1 % B).size ≤ B :=
      le_trans (nat_size_mono' (le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k)))) hsB
    have h0 : (0 : ℕ).size = 0 := by decide
    have h1 : (1 : ℕ).size = 1 := by decide
    simp only [bitLen_valOfNat]; rw [h0, h1]
    have hM1 : (eCur.1.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hM2 : (eCur.2.1.size + 2) * (B.size + 2) ≤ (R + 2) * (B + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hAll : 9 + (2 * (1 + h * (2 * R + 8)) + 2 * (h + 2)) + (2 * (2 * R + 7) + 4) +
        (2 * (2 * R + 7) + 6) + (2 * (1 + h * (R + 3)) + 2 * (R + 2)) +
        (2 * (1 + h * (R + 3)) + 2 * (R + 2)) + ((R + 2) + (B + 2) + (R + 2) * (B + 2)) +
        (2 * (1 + h * (B + 3)) + 2 * (B + 2)) + ((R + 2) + (B + 2) + (R + 2) * (B + 2)) +
        (2 * (1 + h * (B + 3)) + 2 * (B + 2)) + (2 * (h + 2) + 6) ≤
        40 * (h + 2) * (R + 2) * (B + 2) := by
      clear * -; ring_nf; omega
    linarith only [hbl_row, hblE, hblEL, hblER, hblFL, hblFR, hsj, hsB, hs1, hs2, hsm1, hsm2, hM1, hM2, hAll]
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rH)) (seqAssigns bodyList) Inv V
    (fun _ => 40 * (h + 2) * (R + 2) * (B + 2))
    (43 * (h + 2) * (R + 2) * (B + 2))
    (5 * h + 17)
    (detSpec_weaken (detSpec_seqAssigns bodyList _) (fun _ _ => trivial) (by
      rintro env env' ⟨⟨hLH, hLB, hLRow, j, hj, hJ, hEL1, hER1, hFL1, hFR1⟩, hcnd⟩ rfl _
      have hjlt : j < h := by
        rw [(evalExpr_eLt_nat env base rH hJ hLH).1] at hcnd
        exact of_decide_eq_true hcnd
      rw [(hStep env j hjlt hLB hLRow hJ hEL1 hER1 hFL1 hFR1).1]
      refine ⟨⟨by simp [envSet_ne _ (by omega : rH ≠ base), envSet_ne _ hFRH.symm,
          envSet_ne _ (by omega : rH ≠ base + 4), envSet_ne _ hFLH.symm,
          envSet_ne _ hERH.symm, envSet_ne _ hELH.symm, envSet_ne _ (by omega : rH ≠ base + 3),
          envSet_ne _ (by omega : rH ≠ base + 2), envSet_ne _ (by omega : rH ≠ base + 1), hLH],
        by simp [envSet_ne _ (by omega : rB ≠ base), envSet_ne _ hFRB.symm,
          envSet_ne _ (by omega : rB ≠ base + 4), envSet_ne _ hFLB.symm,
          envSet_ne _ hERB.symm, envSet_ne _ hELB.symm, envSet_ne _ (by omega : rB ≠ base + 3),
          envSet_ne _ (by omega : rB ≠ base + 2), envSet_ne _ (by omega : rB ≠ base + 1), hLB],
        by simp [envSet_ne _ (by omega : rRow ≠ base), envSet_ne _ hFRRow.symm,
          envSet_ne _ (by omega : rRow ≠ base + 4), envSet_ne _ hFLRow.symm,
          envSet_ne _ hERRow.symm, envSet_ne _ hELRow.symm, envSet_ne _ (by omega : rRow ≠ base + 3),
          envSet_ne _ (by omega : rRow ≠ base + 2), envSet_ne _ (by omega : rRow ≠ base + 1), hLRow],
        j + 1, by omega, by simp,
        by simp [envSet_ne _ (by omega : rEllL ≠ base), envSet_ne _ hEL_FR, envSet_ne _ (by omega : rEllL ≠ base + 4),
          envSet_ne _ hEL_FL, envSet_ne _ hEL_ER],
        by simp [envSet_ne _ (by omega : rEllR ≠ base), envSet_ne _ hER_FR, envSet_ne _ (by omega : rEllR ≠ base + 4),
          envSet_ne _ hER_FL],
        by simp [envSet_ne _ (by omega : rFL ≠ base), envSet_ne _ hFL_FR, envSet_ne _ (by omega : rFL ≠ base + 4)],
        by simp [envSet_ne _ (by omega : rFR ≠ base)]⟩, ?_⟩
      simp only [V, envSet_self, hJ, natOfVal_valOfNat]; omega)
      (by
        rintro env ⟨⟨hLH, hLB, hLRow, j, _, hJ, hEL1, hER1, hFL1, hFR1⟩, hcnd⟩
        have hjlt : j < h := by
          rw [(evalExpr_eLt_nat env base rH hJ hLH).1] at hcnd
          exact of_decide_eq_true hcnd
        exact (hStep env j hjlt hLB hLRow hJ hEL1 hER1 hFL1 hFR1).2))
    (by
      rintro env ⟨hLH, _, _, j, hj, hJ, _, _, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rH hJ hLH hj
      have hsh := nat_size_le_self' h
      have hG : 5 * h + 17 ≤ 3 * ((h + 2) * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
      have h40 : 40 * (h + 2) * (R + 2) * (B + 2) = 40 * ((h + 2) * (R + 2) * (B + 2)) := by ring
      have h43 : 43 * (h + 2) * (R + 2) * (B + 2) = 43 * ((h + 2) * (R + 2) * (B + 2)) := by ring
      omega)
    (by
      rintro env ⟨hLH, _, _, j, hj, hJ, _, _, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rH hJ hLH hj
      have hsh := nat_size_le_self' h; omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rEllL, .emptyArr), (rEllR, .emptyArr), (rFL, .emptyArr), (rFR, .emptyArr),
                         (base, .const 0)] _)
    hLoop ?_ ?_ ?_
  · rintro env env₁ ⟨hLH, hLB, hLRow⟩ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_cons_eq (evalExpr_emptyArr _), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨by simp [envSet_ne _ (by omega : rH ≠ base), envSet_ne _ hFRH.symm, envSet_ne _ hFLH.symm,
        envSet_ne _ hERH.symm, envSet_ne _ hELH.symm, hLH],
      by simp [envSet_ne _ (by omega : rB ≠ base), envSet_ne _ hFRB.symm, envSet_ne _ hFLB.symm,
        envSet_ne _ hERB.symm, envSet_ne _ hELB.symm, hLB, B],
      by simp [envSet_ne _ (by omega : rRow ≠ base), envSet_ne _ hFRRow.symm, envSet_ne _ hFLRow.symm,
        envSet_ne _ hERRow.symm, envSet_ne _ hELRow.symm, hLRow],
      0, Nat.zero_le h, by simp,
      by simp [envSet_ne _ (by omega : rEllL ≠ base), envSet_ne _ hEL_FR, envSet_ne _ hEL_FL, envSet_ne _ hEL_ER, valOfList],
      by simp [envSet_ne _ (by omega : rEllR ≠ base), envSet_ne _ hER_FR, envSet_ne _ hER_FL, valOfList],
      by simp [envSet_ne _ (by omega : rFL ≠ base), envSet_ne _ hFL_FR, valOfList],
      by simp [envSet_ne _ (by omega : rFR ≠ base), valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hLH, _, _, j, hj, hJ, hEL1, hER1, hFL1, hFR1⟩, hcnd⟩ _ _
    have hnlt : ¬ j < h := by
      rw [(evalExpr_eLt_nat env₂ base rH hJ hLH).1] at hcnd
      exact of_decide_eq_false hcnd
    have hjh : j = h := by omega
    subst hjh
    exact ⟨by rw [hEL1, valOfList_take_ofFn_full]; rfl,
      by rw [hER1, valOfList_take_ofFn_full]; rfl,
      by rw [hFL1, valOfList_take_ofFn_full]; rfl,
      by rw [hFR1, valOfList_take_ofFn_full]; rfl⟩
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_cons_eq (evalExpr_emptyArr _), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    set W := (h + 2) ^ 2 * (R + 2) * (B + 2)
    have hLoopBd : h * (43 * (h + 2) * (R + 2) * (B + 2)) ≤ 43 * W := by
      calc h * (43 * (h + 2) * (R + 2) * (B + 2))
          ≤ (h + 2) * (43 * (h + 2) * (R + 2) * (B + 2)) := Nat.mul_le_mul_right _ (by omega)
        _ = 43 * W := by ring
    have hRem : 1 + 10 + (5 * h + 17) ≤ 7 * W := by
      have : 1 + 10 + (5 * h + 17) ≤ 7 * ((h + 2) ^ 2 * (R + 2) * (B + 2)) := by clear * -; ring_nf; omega
      exact this
    have h50 : 50 * (h + 2) ^ 2 * (R + 2) * (2 ^ k + 2) = 50 * W := by simp only [W, B]; ring
    omega

/-- Compute the four routing arrays `(swL, swR, enL, enR)` of `mkDetPackedBank hh m`
from `(M, h, R, k, 2^k, mVal)` using `progExtPerm`, `progSetBenes`, and `progEnSet`.
Modifies `rSwL, rSwR, rEnL, rEnR` and `base .. base + 35`. -/
def progBuildRouting (rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base : ℕ) : DetProg :=
  .seq (seqAssigns [(rSwL, .emptyArr), (rSwR, .emptyArr), (rEnL, .emptyArr), (rEnR, .emptyArr),
                    (base, .const 0)])
    (.while (eLt (.var base) (.var rM))
      (.seq (.assign (base + 1) (.get (.var rMVal) (.var base)))
        (.seq (progExtractRow rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6))
          (.seq (progExtPerm rK (base + 4) (base + 6) (base + 10))
            (.seq (progSetBenes rK (base + 6) (base + 7) (base + 10))
              (.seq (.assign rSwL (.push (.var rSwL) (.var (base + 7))))
                (.seq (progExtPerm rK (base + 5) (base + 6) (base + 10))
                  (.seq (progSetBenes rK (base + 6) (base + 7) (base + 10))
                    (.seq (.assign rSwR (.push (.var rSwR) (.var (base + 7))))
                      (.seq (progEnSet rR (base + 2) (base + 7) (base + 10))
                        (.seq (.assign rEnL (.push (.var rEnL) (.var (base + 7))))
                          (.seq (progEnSet rR (base + 3) (base + 7) (base + 10))
                            (seqAssigns
                              [(rEnR, .push (.var rEnR) (.var (base + 7))),
                               (base, .add (.var base) (.const 1))])))))))))))))

lemma progBuildRouting_mods (rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base : ℕ) :
    (progBuildRouting rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base).mods ⊆
      insert rSwL (insert rSwR (insert rEnL (insert rEnR (Finset.Ico base (base + 36))))) := by
  intro r hr
  simp only [progBuildRouting, seqAssigns, Stmt.mods, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, Finset.mem_Ico] at hr ⊢
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | h1
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h1 with rfl | hER | hEP1 | hSB1 | rfl | hEP2 | hSB2 | rfl | hES1 | rfl | hES2 | (rfl | rfl)
    · omega
    · have := progExtractRow_mods rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6) hER
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · have := progExtPerm_mods rK (base + 4) (base + 6) (base + 10) hEP1
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · have := progSetBenes_mods rK (base + 6) (base + 7) (base + 10) hSB1
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · have := progExtPerm_mods rK (base + 5) (base + 6) (base + 10) hEP2
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · have := progSetBenes_mods rK (base + 6) (base + 7) (base + 10) hSB2
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · have := progEnSet_mods rR (base + 2) (base + 7) (base + 10) hES1
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · have := progEnSet_mods rR (base + 3) (base + 7) (base + 10) hES2
      simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
    · omega
    · omega

private lemma progBuildRouting_enCost_le (M h R B k : ℕ) :
    R * (6 * R + 7 * R.size + 39) +
    h * (2 * (h * (R.size + 3)) + 8 * R + 9 * h.size + 2 * R.size + 52) +
    2 * (h * (R.size + 3)) + 5 * R.size + 5 * h.size + 65 ≤
    100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2) := by
  have hsR := nat_size_le_self' R
  have hsh := nat_size_le_self' h
  have hA1 : R * (6 * R + 7 * R.size + 39) ≤ R * (13 * R + 39) := Nat.mul_le_mul_left R (by omega)
  have hA2 : h * (R.size + 3) ≤ h * (R + 3) := Nat.mul_le_mul_left h (by omega)
  have hA3 : h * (2 * (h * (R.size + 3)) + 8 * R + 9 * h.size + 2 * R.size + 52) ≤
      h * (2 * (h * (R + 3)) + 10 * R + 9 * h + 52) := Nat.mul_le_mul_left h (by omega)
  have hR2_le : R + 2 ≤ (R + 2) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 2)
  have hR2_3 : (R + 2) ^ 2 ≤ (R + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 2 ≤ 3)
  have hR1_3 : R + 2 ≤ (R + 2) ^ 3 := le_trans hR2_le hR2_3
  have hh1_2 : h + 2 ≤ (h + 2) ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ h + 2) (by decide : 1 ≤ 2)
  have hT1 : R * (13 * R + 39) ≤ 20 * ((h + 2) ^ 2 * (R + 2) ^ 3) := by
    have h1 : R * (13 * R + 39) ≤ (R + 2) * (20 * (R + 2)) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (R + 2) * (20 * (R + 2)) = 20 * (R + 2) ^ 2 := by ring
    have h3 : 1 ≤ (h + 2) ^ 2 := Nat.pow_pos (by omega)
    have h4 : (R + 2) ^ 2 ≤ (h + 2) ^ 2 * (R + 2) ^ 3 :=
      le_trans (Nat.le_mul_of_pos_left _ h3) (Nat.mul_le_mul_left _ hR2_3)
    omega
  have hT2 : h * (2 * (h * (R + 3)) + 10 * R + 9 * h + 52) ≤ 40 * ((h + 2) ^ 2 * (R + 2) ^ 3) := by
    have h1 : h * (R + 3) ≤ (h + 2) * (2 * (R + 2)) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 10 * R + 9 * h + 52 ≤ 36 * ((h + 2) * (R + 2)) := by nlinarith
    have h3 : 2 * (h * (R + 3)) + 10 * R + 9 * h + 52 ≤ 40 * ((h + 2) * (R + 2)) := by
      have : 2 * ((h + 2) * (2 * (R + 2))) = 4 * ((h + 2) * (R + 2)) := by ring
      omega
    have h4 : h * (2 * (h * (R + 3)) + 10 * R + 9 * h + 52) ≤ (h + 2) * (40 * ((h + 2) * (R + 2))) :=
      Nat.mul_le_mul (by omega) h3
    have h5 : (h + 2) * (40 * ((h + 2) * (R + 2))) = 40 * ((h + 2) ^ 2 * (R + 2)) := by ring
    have h6 : (h + 2) ^ 2 * (R + 2) ≤ (h + 2) ^ 2 * (R + 2) ^ 3 := Nat.mul_le_mul_left _ hR1_3
    omega
  have hT3 : 2 * (h * (R + 3)) + 5 * R + 5 * h + 65 ≤ 40 * ((h + 2) ^ 2 * (R + 2) ^ 3) := by
    have h1 : h * (R + 3) ≤ (h + 2) * (2 * (R + 2)) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 4 * ((h + 2) * (R + 2)) + 5 * R + 5 * h + 65 ≤ 40 * ((h + 2) * (R + 2)) := by nlinarith
    have h3 : (h + 2) * (R + 2) ≤ (h + 2) ^ 2 * (R + 2) ^ 3 := Nat.mul_le_mul hh1_2 hR1_3
    have h4 : 2 * ((h + 2) * (2 * (R + 2))) = 4 * ((h + 2) * (R + 2)) := by ring
    omega
  have hC' : 1 ≤ (M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hD : 100 * ((h + 2) ^ 2 * (R + 2) ^ 3) ≤
      100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2) := by
    calc 100 * ((h + 2) ^ 2 * (R + 2) ^ 3)
        = 100 * (((h + 2) ^ 2 * (R + 2) ^ 3) * 1) := by ring
      _ ≤ 100 * (((h + 2) ^ 2 * (R + 2) ^ 3) * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2)) :=
          Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ hC')
      _ = 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2) := by ring
  omega

/-- Stages 9–12 of the `progBuildRouting` loop body: left/right enable masks and counter increment. -/
private lemma progBuildRouting_tail9_12 (rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base : ℕ)
    (hM : rM < base) (hH : rH < base) (hR : rR < base) (hK : rK < base) (hB : rB < base) (hMV : rMVal < base)
    (hSL : rSwL < base) (hSR : rSwR < base) (hEL : rEnL < base) (hER : rEnR < base)
    (hEL_in : rEnL ≠ rM ∧ rEnL ≠ rH ∧ rEnL ≠ rR ∧ rEnL ≠ rK ∧ rEnL ≠ rB ∧ rEnL ≠ rMVal)
    (hER_in : rEnR ≠ rM ∧ rEnR ≠ rH ∧ rEnR ≠ rR ∧ rEnR ≠ rK ∧ rEnR ≠ rB ∧ rEnR ≠ rMVal)
    (hOutDisj : rSwL ≠ rSwR ∧ rSwL ≠ rEnL ∧ rSwL ≠ rEnR ∧ rSwR ≠ rEnL ∧ rSwR ≠ rEnR ∧ rEnL ≠ rEnR)
    {R M h k : ℕ} (hh : h ≤ 2 ^ k) (m : Fin M → Fin h → Fin R × Fin R) (i : ℕ) (hilt : i < M) :
    let B := 2 ^ k
    let b := mkDetPackedBank hh m
    let aF : Fin M := ⟨i, hilt⟩
    let row := m aF
    let ellL : Fin h → Fin R := fun j => (row j).1
    let ellR : Fin h → Fin R := fun j => (row j).2
    let fL : Fin h → Fin B := fun j => ⟨(row j).1.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let fR : Fin h → Fin B := fun j => ⟨(row j).2.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let KeepIn : (ℕ → Val) → Prop := fun e =>
      e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rR = valOfNat R ∧
      e rK = valOfNat k ∧ e rB = valOfNat B ∧
      e rMVal = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
    let KeepExt : (ℕ → Val) → Prop := fun e =>
      KeepIn e ∧ e base = valOfNat i ∧
      e (base + 2) = valOfFinNat ellL ∧ e (base + 3) = valOfFinNat ellR ∧
      e (base + 4) = valOfFinNat fL ∧ e (base + 5) = valOfFinNat fR
    let StepR := (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2
    DetSpec
      (.seq (progEnSet rR (base + 2) (base + 7) (base + 10))
        (.seq (.assign rEnL (.push (.var rEnL) (.var (base + 7))))
          (.seq (progEnSet rR (base + 3) (base + 7) (base + 10))
            (seqAssigns
              [(rEnR, .push (.var rEnR) (.var (base + 7))),
               (base, .add (.var base) (.const 1))]))))
      (fun e =>
        KeepExt e ∧
        e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
        e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
        e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
        e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i))
      (fun _ e' =>
        KeepIn e' ∧ e' base = valOfNat (i + 1) ∧
        e' rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
        e' rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
        e' rEnL = valOfList valOfBits ((List.ofFn b.enL).take (i + 1)) ∧
        e' rEnR = valOfList valOfBits ((List.ofFn b.enR).take (i + 1)))
      (fun _ => 403 * StepR) := by
  dsimp only
  set B := 2 ^ k
  let b := mkDetPackedBank hh m
  let aF : Fin M := ⟨i, hilt⟩
  let row := m aF
  let ellL : Fin h → Fin R := fun j => (row j).1
  let ellR : Fin h → Fin R := fun j => (row j).2
  let fL : Fin h → Fin B := fun j => ⟨(row j).1.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  let fR : Fin h → Fin B := fun j => ⟨(row j).2.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
  let KeepIn : (ℕ → Val) → Prop := fun e =>
    e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rR = valOfNat R ∧
    e rK = valOfNat k ∧ e rB = valOfNat B ∧
    e rMVal = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
  let KeepExt : (ℕ → Val) → Prop := fun e =>
    KeepIn e ∧ e base = valOfNat i ∧
    e (base + 2) = valOfFinNat ellL ∧ e (base + 3) = valOfFinNat ellR ∧
    e (base + 4) = valOfFinNat fL ∧ e (base + 5) = valOfFinNat fR
  set StepR := (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2
  have hStepR_pos : 1 ≤ StepR :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hbl_enPref : ∀ (f : Fin M → Fin b.R → Bool),
      (valOfList valOfBits ((List.ofFn f).take i)).bitLen ≤ 1 + M * (2 + 4 * R) := by
    intro f
    have h1 := bitLen_valOfList_le (enc := valOfBits) (xs := (List.ofFn f).take i)
      (B := 1 + 4 * R) (fun bs _ => bitLen_valOfBits_le bs)
    have hlen : ((List.ofFn f).take i).length ≤ M := by simp
    have h2 : ((List.ofFn f).take i).length * (1 + (1 + 4 * R)) ≤ M * (2 + 4 * R) :=
      Nat.mul_le_mul hlen (by omega)
    omega
  have hKeepExtFrame : ∀ {e e' : ℕ → Val},
      (∀ r, r ≠ base + 6 → r ≠ base + 7 → r < base + 10 → e' r = e r) →
      KeepExt e → KeepExt e' := by
    intro e e' hfr h
    exact ⟨⟨by rw [hfr rM (by omega) (by omega) (by omega), h.1.1],
      by rw [hfr rH (by omega) (by omega) (by omega), h.1.2.1],
      by rw [hfr rR (by omega) (by omega) (by omega), h.1.2.2.1],
      by rw [hfr rK (by omega) (by omega) (by omega), h.1.2.2.2.1],
      by rw [hfr rB (by omega) (by omega) (by omega), h.1.2.2.2.2.1],
      by rw [hfr rMVal (by omega) (by omega) (by omega), h.1.2.2.2.2.2]⟩,
      by rw [hfr base (by omega) (by omega) (by omega), h.2.1],
      by rw [hfr (base + 2) (by omega) (by omega) (by omega), h.2.2.1],
      by rw [hfr (base + 3) (by omega) (by omega) (by omega), h.2.2.2.1],
      by rw [hfr (base + 4) (by omega) (by omega) (by omega), h.2.2.2.2.1],
      by rw [hfr (base + 5) (by omega) (by omega) (by omega), h.2.2.2.2.2]⟩
  let P8 : (ℕ → Val) → Prop := fun e =>
    KeepExt e ∧
    e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
    e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
    e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
    e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
  let P9 : (ℕ → Val) → Prop := fun e => P8 e ∧ e (base + 7) = valOfBits (b.enL aF)
  let P10 : (ℕ → Val) → Prop := fun e =>
    KeepExt e ∧
    e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
    e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
    e rEnL = valOfList valOfBits ((List.ofFn b.enL).take (i + 1)) ∧
    e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
  let P11 : (ℕ → Val) → Prop := fun e => P10 e ∧ e (base + 7) = valOfBits (b.enR aF)
  have hEnCost := progBuildRouting_enCost_le M h R B k
  have hMR_to_Step : 100 * ((M + 2) * (R + 2) ^ 3) ≤ 100 * StepR := by
    have h4 : 1 ≤ (h + 2) ^ 2 * (B + 2) ^ 3 * (k + 2) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    calc 100 * ((M + 2) * (R + 2) ^ 3) = 100 * ((M + 2) * (R + 2) ^ 3 * 1) := by rw [mul_one]
      _ ≤ 100 * ((M + 2) * (R + 2) ^ 3 * ((h + 2) ^ 2 * (B + 2) ^ 3 * (k + 2) ^ 2)) :=
          Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ h4)
      _ = 100 * StepR := by dsimp only [StepR]; ac_rfl
  have hEnPushBd : 1 + (2 * (1 + M * (2 + 4 * R)) + 2 * (1 + 4 * R)) + (2 * (M + 2) + 6) ≤
      100 * ((M + 2) * (R + 2) ^ 3) := by
    have hR1 : R + 2 ≤ (R + 2) ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 3)
    have hRpos : 1 ≤ (R + 2) ^ 3 := Nat.pow_pos (by omega)
    have hMR1 : 1 ≤ (M + 2) * (R + 2) ^ 3 := Nat.mul_pos (by omega) hRpos
    have hM1 : M + 2 ≤ (M + 2) * (R + 2) ^ 3 := Nat.le_mul_of_pos_right _ hRpos
    have h4R : 2 + 4 * R ≤ 4 * (R + 2) ^ 3 := by omega
    have hMul : M * (2 + 4 * R) ≤ (M + 2) * (4 * (R + 2) ^ 3) := Nat.mul_le_mul (by omega) h4R
    have hMulEq : (M + 2) * (4 * (R + 2) ^ 3) = 4 * ((M + 2) * (R + 2) ^ 3) := by ring
    have hR4 : 1 + 4 * R ≤ 4 * ((M + 2) * (R + 2) ^ 3) := by
      have := Nat.le_mul_of_pos_left ((R + 2) ^ 3) (by omega : 0 < M + 2)
      omega
    omega
  -- Stage 9: progEnSet (left)
  have hS9 : DetSpec (progEnSet rR (base + 2) (base + 7) (base + 10))
      P8 (fun _ e' => P9 e') (fun _ => 100 * StepR) :=
    detSpec_weaken
      (progEnSet_spec_raw rR (base + 2) (base + 7) (base + 10)
        (by omega) (by omega) (by omega) (by omega) (by omega) ellL)
      (fun _ h => ⟨h.1.1.2.2.1, h.1.2.2.1⟩)
      (fun e e' h hOut hfr => by
        have hfr' := frame_of_mods_Ico (progEnSet_mods rR (base + 2) (base + 7) (base + 10)) hfr
        exact ⟨⟨hKeepExtFrame (fun r _ hr2 hb => hfr' r hr2 hb) h.1,
          by rw [hfr' rSwL (by omega) (by omega), h.2.1],
          by rw [hfr' rSwR (by omega) (by omega), h.2.2.1],
          by rw [hfr' rEnL (by omega) (by omega), h.2.2.2.1],
          by rw [hfr' rEnR (by omega) (by omega), h.2.2.2.2]⟩, hOut⟩)
      (fun _ _ => hEnCost)
  -- Stage 10: push enL
  have hS10 : DetSpec (.assign rEnL (.push (.var rEnL) (.var (base + 7))))
      P9 (fun _ e' => P10 e') (fun _ => 100 * StepR) := by
    refine detSpec_weaken (detSpec_assign rEnL (.push (.var rEnL) (.var (base + 7))) P9)
      (fun _ h => h) ?_ ?_
    · rintro e e' ⟨⟨hKE, hSL1, hSR1, hEL1, hER1⟩, hEn1⟩ rfl _
      have hp := evalExpr_push_var e rEnL (base + 7) (v := valOfBits (b.enL aF))
        (by rw [hEL1, valOfList_eq_arr]) hEn1
      dsimp only [aF] at hp
      rw [valOfList_take_ofFn_succ valOfBits b.enL hilt, ← valOfList_eq_arr] at hp
      rw [hp]
      exact ⟨⟨⟨by simp [envSet_ne _ hEL_in.1.symm, hKE.1.1],
        by simp [envSet_ne _ hEL_in.2.1.symm, hKE.1.2.1],
        by simp [envSet_ne _ hEL_in.2.2.1.symm, hKE.1.2.2.1],
        by simp [envSet_ne _ hEL_in.2.2.2.1.symm, hKE.1.2.2.2.1],
        by simp [envSet_ne _ hEL_in.2.2.2.2.1.symm, hKE.1.2.2.2.2.1],
        by simp [envSet_ne _ hEL_in.2.2.2.2.2.symm, hKE.1.2.2.2.2.2]⟩,
        by simp [envSet_ne _ (by omega : base ≠ rEnL), hKE.2.1],
        by simp [envSet_ne _ (by omega : base + 2 ≠ rEnL), hKE.2.2.1],
        by simp [envSet_ne _ (by omega : base + 3 ≠ rEnL), hKE.2.2.2.1],
        by simp [envSet_ne _ (by omega : base + 4 ≠ rEnL), hKE.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : base + 5 ≠ rEnL), hKE.2.2.2.2.2]⟩,
        by simp [envSet_ne _ hOutDisj.2.1, hSL1],
        by simp [envSet_ne _ hOutDisj.2.2.2.1, hSR1],
        by simp,
        by simp [envSet_ne _ hOutDisj.2.2.2.2.2.symm, hER1]⟩
    · rintro e ⟨⟨_, _, _, hEL1, _⟩, hEn1⟩
      have hp := evalExpr_push_var e rEnL (base + 7) (v := valOfBits (b.enL aF))
        (by rw [hEL1, valOfList_eq_arr]) hEn1
      rw [← valOfList_eq_arr] at hp; rw [hp]; dsimp only
      have h1 : (valOfList valOfBits ((List.ofFn b.enL).take i)).bitLen ≤ 1 + M * (2 + 4 * R) :=
        hbl_enPref b.enL
      have h2 : (valOfBits (b.enL aF)).bitLen ≤ 1 + 4 * R := bitLen_valOfBits_le (b.enL aF)
      omega
  -- Stage 11: progEnSet (right)
  have hS11 : DetSpec (progEnSet rR (base + 3) (base + 7) (base + 10))
      P10 (fun _ e' => P11 e') (fun _ => 100 * StepR) :=
    detSpec_weaken
      (progEnSet_spec_raw rR (base + 3) (base + 7) (base + 10)
        (by omega) (by omega) (by omega) (by omega) (by omega) ellR)
      (fun _ h => ⟨h.1.1.2.2.1, h.1.2.2.2.1⟩)
      (fun e e' h hOut hfr => by
        have hfr' := frame_of_mods_Ico (progEnSet_mods rR (base + 3) (base + 7) (base + 10)) hfr
        exact ⟨⟨hKeepExtFrame (fun r _ hr2 hb => hfr' r hr2 hb) h.1,
          by rw [hfr' rSwL (by omega) (by omega), h.2.1],
          by rw [hfr' rSwR (by omega) (by omega), h.2.2.1],
          by rw [hfr' rEnL (by omega) (by omega), h.2.2.2.1],
          by rw [hfr' rEnR (by omega) (by omega), h.2.2.2.2]⟩, hOut⟩)
      (fun _ _ => hEnCost)
  -- Stage 12: push enR and increment base
  have hS12 : DetSpec
      (seqAssigns [(rEnR, .push (.var rEnR) (.var (base + 7))),
                   (base, .add (.var base) (.const 1))])
      P11
      (fun _ e' =>
        KeepIn e' ∧ e' base = valOfNat (i + 1) ∧
        e' rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
        e' rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
        e' rEnL = valOfList valOfBits ((List.ofFn b.enL).take (i + 1)) ∧
        e' rEnR = valOfList valOfBits ((List.ofFn b.enR).take (i + 1)))
      (fun _ => 100 * StepR) := by
    refine detSpec_weaken (detSpec_seqAssigns _ _) (fun _ _ => trivial) ?_ ?_
    · rintro e e' ⟨⟨hKE, hSL1, hSR1, hEL1, hER1⟩, hEn1⟩ rfl _
      have hp := evalExpr_push_var e rEnR (base + 7) (v := valOfBits (b.enR aF))
        (by rw [hER1, valOfList_eq_arr]) hEn1
      dsimp only [aF] at hp
      rw [valOfList_take_ofFn_succ valOfBits b.enR hilt, ← valOfList_eq_arr] at hp
      have ha := evalExpr_add_one
        (envSet e rEnR (valOfList valOfBits ((List.ofFn b.enR).take (i + 1)))) base
        (by rw [envSet_ne _ (by omega : base ≠ rEnR), hKE.2.1])
      rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]
      exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base), envSet_ne _ hER_in.1.symm, hKE.1.1],
        by simp [envSet_ne _ (by omega : rH ≠ base), envSet_ne _ hER_in.2.1.symm, hKE.1.2.1],
        by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hER_in.2.2.1.symm, hKE.1.2.2.1],
        by simp [envSet_ne _ (by omega : rK ≠ base), envSet_ne _ hER_in.2.2.2.1.symm, hKE.1.2.2.2.1],
        by simp [envSet_ne _ (by omega : rB ≠ base), envSet_ne _ hER_in.2.2.2.2.1.symm, hKE.1.2.2.2.2.1],
        by simp [envSet_ne _ (by omega : rMVal ≠ base), envSet_ne _ hER_in.2.2.2.2.2.symm, hKE.1.2.2.2.2.2]⟩,
        by simp,
        by simp [envSet_ne _ (by omega : rSwL ≠ base), envSet_ne _ hOutDisj.2.2.1, hSL1],
        by simp [envSet_ne _ (by omega : rSwR ≠ base), envSet_ne _ hOutDisj.2.2.2.2.1, hSR1],
        by simp [envSet_ne _ (by omega : rEnL ≠ base), envSet_ne _ hOutDisj.2.2.2.2.2, hEL1],
        by simp [envSet_ne _ (by omega : rEnR ≠ base)]⟩
    · rintro e ⟨⟨hKE, _, _, _, hER1⟩, hEn1⟩
      have hp := evalExpr_push_var e rEnR (base + 7) (v := valOfBits (b.enR aF))
        (by rw [hER1, valOfList_eq_arr]) hEn1
      rw [← valOfList_eq_arr] at hp
      have ha := evalExpr_add_one
        (envSet e rEnR (.arr (((List.ofFn b.enR).take i).map valOfBits ++ [valOfBits (b.enR aF)])))
        base (by rw [envSet_ne _ (by omega : base ≠ rEnR), hKE.2.1])
      rw [evalAssigns_cons_eq hp, evalAssigns_singleton_eq ha]; dsimp only
      have h1 : (valOfList valOfBits ((List.ofFn b.enR).take i)).bitLen ≤ 1 + M * (2 + 4 * R) :=
        hbl_enPref b.enR
      have h2 : (valOfBits (b.enR aF)).bitLen ≤ 1 + 4 * R := bitLen_valOfBits_le (b.enR aF)
      have hsi : i.size ≤ M := le_trans (nat_size_mono' (le_of_lt hilt)) (nat_size_le_self' M)
      simp only [bitLen_valOfNat]; omega
  have c11 := detSpec_seq_chain hS11 hS12 (B := fun _ => 201 * StepR)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
  have c10 := detSpec_seq_chain hS10 c11 (B := fun _ => 302 * StepR)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
  exact detSpec_seq_chain hS9 c10 (B := fun _ => 403 * StepR)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)

theorem progBuildRouting_spec (rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base : ℕ)
    (hM : rM < base) (hH : rH < base) (hR : rR < base) (hK : rK < base) (hB : rB < base) (hMV : rMVal < base)
    (hSL : rSwL < base) (hSR : rSwR < base) (hEL : rEnL < base) (hER : rEnR < base)
    (hSL_in : rSwL ≠ rM ∧ rSwL ≠ rH ∧ rSwL ≠ rR ∧ rSwL ≠ rK ∧ rSwL ≠ rB ∧ rSwL ≠ rMVal)
    (hSR_in : rSwR ≠ rM ∧ rSwR ≠ rH ∧ rSwR ≠ rR ∧ rSwR ≠ rK ∧ rSwR ≠ rB ∧ rSwR ≠ rMVal)
    (hEL_in : rEnL ≠ rM ∧ rEnL ≠ rH ∧ rEnL ≠ rR ∧ rEnL ≠ rK ∧ rEnL ≠ rB ∧ rEnL ≠ rMVal)
    (hER_in : rEnR ≠ rM ∧ rEnR ≠ rH ∧ rEnR ≠ rR ∧ rEnR ≠ rK ∧ rEnR ≠ rB ∧ rEnR ≠ rMVal)
    (hOutDisj : rSwL ≠ rSwR ∧ rSwL ≠ rEnL ∧ rSwL ≠ rEnR ∧ rSwR ≠ rEnL ∧ rSwR ≠ rEnR ∧ rEnL ≠ rEnR)
    {R M h k : ℕ} (hh : h ≤ 2 ^ k) (m : Fin M → Fin h → Fin R × Fin R) :
    DetSpec (progBuildRouting rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base)
      (fun env =>
        env rM = valOfNat M ∧ env rH = valOfNat h ∧ env rR = valOfNat R ∧
        env rK = valOfNat k ∧ env rB = valOfNat (2 ^ k) ∧
        env rMVal = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m)
      (fun _ env' =>
        env' rSwL = valOfFinVec (valOfSwI k) (mkDetPackedBank hh m).swL ∧
        env' rSwR = valOfFinVec (valOfSwI k) (mkDetPackedBank hh m).swR ∧
        env' rEnL = valOfFinVec valOfBits (mkDetPackedBank hh m).enL ∧
        env' rEnR = valOfFinVec valOfBits (mkDetPackedBank hh m).enR)
      (fun _ => 45000 * (M + 2) ^ 2 * (h + 2) ^ 2 * (R + 2) ^ 3 * (2 ^ k + 2) ^ 3 * (k + 2) ^ 2) := by
  set B := 2 ^ k
  let b := mkDetPackedBank hh m
  have hbl_m : (valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m).bitLen ≤
      1 + M * (2 + h * (2 * R + 8)) := by
    have h1 := bitLen_valOfFinVec_le
      (enc := fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) (f := m)
      (B := 1 + h * (2 * R + 8)) (fun a => by
        have h2 := bitLen_valOfFinVec_le (enc := valOfEdge) (f := m a) (B := 2 * R + 7)
          (fun j => le_trans (bitLen_valOfEdge_le (m a j)) (by have := nat_size_le_self' R; omega))
        simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h2)
    simpa only [show 1 + (1 + h * (2 * R + 8)) = 2 + h * (2 * R + 8) by omega] using h1
  have hbl_swPref : ∀ (f : Fin M → Bank.SwI b.k → Bool) (i : ℕ), i ≤ M →
      (valOfList (valOfSwI k) ((List.ofFn f).take i)).bitLen ≤ 1 + M * (1 + 8 * (k + 1) * B) := by
    intro f i _
    have h1 : (valOfList (valOfSwI k) ((List.ofFn f).take i)).bitLen ≤
        1 + ((List.ofFn f).take i).length * (1 + 8 * (k + 1) * B) :=
      bitLen_valOfList_le (enc := valOfSwI k) (xs := (List.ofFn f).take i)
        (B := 8 * (k + 1) * B) (fun sw _ => bitLen_valOfSwI_le k sw)
    have hlen : ((List.ofFn f).take i).length ≤ M := by simp
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 1)
  let KeepIn : (ℕ → Val) → Prop := fun e =>
    e rM = valOfNat M ∧ e rH = valOfNat h ∧ e rR = valOfNat R ∧
    e rK = valOfNat k ∧ e rB = valOfNat B ∧
    e rMVal = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
  let Inv : (ℕ → Val) → Prop := fun env =>
    KeepIn env ∧ ∃ i ≤ M, env base = valOfNat i ∧
      env rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take i) ∧
      env rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take i) ∧
      env rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
      env rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
  set V : (ℕ → Val) → ℕ := fun env =>
    match natOfVal (env base) with
    | some i => M - i
    | none => 0
  set StepR := (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2
  have hStepR_pos : 1 ≤ StepR :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hMHR_pos : 1 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hBK_pos : 1 ≤ (B + 2) ^ 3 * (k + 2) ^ 2 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hHR_pos : 1 ≤ (h + 2) ^ 2 * (R + 2) ^ 3 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hSwPushBd : 2 * (1 + M * (1 + 8 * (k + 1) * B)) + 2 * (8 * (k + 1) * B) ≤ 100 * StepR := by
    have hB1 : B ≤ (B + 2) ^ 3 := le_trans (by omega : B ≤ B + 2)
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ B + 2) (by decide : 1 ≤ 3))
    have hk1 : k + 1 ≤ (k + 2) ^ 2 := le_trans (by omega : k + 1 ≤ k + 2)
      (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ k + 2) (by decide : 1 ≤ 2))
    have hBK : (k + 1) * B ≤ (B + 2) ^ 3 * (k + 2) ^ 2 := by
      rw [mul_comm (k + 1)]; exact Nat.mul_le_mul hB1 hk1
    have h8BK : 8 * (k + 1) * B = 8 * ((k + 1) * B) := mul_assoc 8 (k + 1) B
    have hMBK : M * (1 + 8 * (k + 1) * B) ≤ (M + 2) * (9 * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hMBK_eq : (M + 2) * (9 * ((B + 2) ^ 3 * (k + 2) ^ 2)) =
        9 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2) := by ac_rfl
    have hT2 : 8 * (k + 1) * B ≤ 8 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2) := by
      have h1 : (B + 2) ^ 3 * (k + 2) ^ 2 ≤ (M + 2) * ((B + 2) ^ 3 * (k + 2) ^ 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (M + 2) * ((B + 2) ^ 3 * (k + 2) ^ 2) = (M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2 :=
        (mul_assoc _ _ _).symm
      omega
    have hMBK1 : 1 ≤ (M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have h3 : 2 * (1 + M * (1 + 8 * (k + 1) * B)) + 2 * (8 * (k + 1) * B) ≤
        100 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2) := by omega
    have h5 : 100 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2) ≤ 100 * StepR := by
      calc 100 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2)
          = 100 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2 * 1) := by rw [mul_one]
        _ ≤ 100 * ((M + 2) * (B + 2) ^ 3 * (k + 2) ^ 2 * ((h + 2) ^ 2 * (R + 2) ^ 3)) :=
            Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ hHR_pos)
        _ = 100 * StepR := by dsimp only [StepR]; ac_rfl
    omega
  have hBody : DetSpec
      (.seq (.assign (base + 1) (.get (.var rMVal) (.var base)))
        (.seq (progExtractRow rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6))
          (.seq (progExtPerm rK (base + 4) (base + 6) (base + 10))
            (.seq (progSetBenes rK (base + 6) (base + 7) (base + 10))
              (.seq (.assign rSwL (.push (.var rSwL) (.var (base + 7))))
                (.seq (progExtPerm rK (base + 5) (base + 6) (base + 10))
                  (.seq (progSetBenes rK (base + 6) (base + 7) (base + 10))
                    (.seq (.assign rSwR (.push (.var rSwR) (.var (base + 7))))
                      (.seq (progEnSet rR (base + 2) (base + 7) (base + 10))
                        (.seq (.assign rEnL (.push (.var rEnL) (.var (base + 7))))
                          (.seq (progEnSet rR (base + 3) (base + 7) (base + 10))
                            (seqAssigns
                              [(rEnR, .push (.var rEnR) (.var (base + 7))),
                               (base, .add (.var base) (.const 1))]))))))))))))
      (fun env => Inv env ∧ (evalExpr env (eLt (.var base) (.var rM))).1.toBool = true)
      (fun env env' => Inv env' ∧ V env' < V env)
      (fun _ => 40000 * StepR) := by
    rintro env ⟨⟨hKI, i, hi, hI, hSL0, hSR0, hEL0, hER0⟩, hcond⟩
    have hilt : i < M := by
      rw [(evalExpr_eLt_nat env base rM hI hKI.1).1] at hcond
      exact of_decide_eq_true hcond
    let aF : Fin M := ⟨i, hilt⟩
    let row := m aF
    let ellL : Fin h → Fin R := fun j => (row j).1
    let ellR : Fin h → Fin R := fun j => (row j).2
    let fL : Fin h → Fin B := fun j => ⟨(row j).1.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let fR : Fin h → Fin B := fun j => ⟨(row j).2.1 % B, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let πL := extPermNat hh fL h
    let πR := extPermNat hh fR h
    let KeepExt : (ℕ → Val) → Prop := fun e =>
      KeepIn e ∧ e base = valOfNat i ∧
      e (base + 2) = valOfFinNat ellL ∧ e (base + 3) = valOfFinNat ellR ∧
      e (base + 4) = valOfFinNat fL ∧ e (base + 5) = valOfFinNat fR
    let P1 : (ℕ → Val) → Prop := fun e =>
      KeepIn e ∧ e base = valOfNat i ∧ e (base + 1) = valOfFinVec valOfEdge row ∧
      e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take i) ∧
      e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take i) ∧
      e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
      e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
    let P2 : (ℕ → Val) → Prop := fun e =>
      KeepExt e ∧
      e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take i) ∧
      e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take i) ∧
      e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
      e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
    let P3 : (ℕ → Val) → Prop := fun e => P2 e ∧ e (base + 6) = valOfFinNat (fun x => πL x)
    let P4 : (ℕ → Val) → Prop := fun e => P2 e ∧ e (base + 7) = valOfSwI k (b.swL aF)
    let P5 : (ℕ → Val) → Prop := fun e =>
      KeepExt e ∧
      e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
      e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take i) ∧
      e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
      e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
    let P6 : (ℕ → Val) → Prop := fun e => P5 e ∧ e (base + 6) = valOfFinNat (fun x => πR x)
    let P7 : (ℕ → Val) → Prop := fun e => P5 e ∧ e (base + 7) = valOfSwI k (b.swR aF)
    let P8 : (ℕ → Val) → Prop := fun e =>
      KeepExt e ∧
      e rSwL = valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) ∧
      e rSwR = valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) ∧
      e rEnL = valOfList valOfBits ((List.ofFn b.enL).take i) ∧
      e rEnR = valOfList valOfBits ((List.ofFn b.enR).take i)
    have hKeepExtFrame : ∀ {e e' : ℕ → Val},
        (∀ r, r ≠ base + 6 → r ≠ base + 7 → r < base + 10 → e' r = e r) →
        KeepExt e → KeepExt e' := by
      intro e e' hfr h
      exact ⟨⟨by rw [hfr rM (by omega) (by omega) (by omega), h.1.1],
        by rw [hfr rH (by omega) (by omega) (by omega), h.1.2.1],
        by rw [hfr rR (by omega) (by omega) (by omega), h.1.2.2.1],
        by rw [hfr rK (by omega) (by omega) (by omega), h.1.2.2.2.1],
        by rw [hfr rB (by omega) (by omega) (by omega), h.1.2.2.2.2.1],
        by rw [hfr rMVal (by omega) (by omega) (by omega), h.1.2.2.2.2.2]⟩,
        by rw [hfr base (by omega) (by omega) (by omega), h.2.1],
        by rw [hfr (base + 2) (by omega) (by omega) (by omega), h.2.2.1],
        by rw [hfr (base + 3) (by omega) (by omega) (by omega), h.2.2.2.1],
        by rw [hfr (base + 4) (by omega) (by omega) (by omega), h.2.2.2.2.1],
        by rw [hfr (base + 5) (by omega) (by omega) (by omega), h.2.2.2.2.2]⟩
    -- Stage 1: get row
    have hS1 : DetSpec (.assign (base + 1) (.get (.var rMVal) (.var base)))
        (fun e => e = env) (fun _ e₁ => P1 e₁) (fun _ => 100 * StepR) := by
      refine detSpec_weaken (detSpec_assign (base + 1) (.get (.var rMVal) (.var base)) _)
        (fun _ _ => trivial) ?_ ?_
      · rintro e e₁ hEq rfl _; subst hEq
        have hg := evalExpr_get e rMVal base (by rw [hKI.2.2.2.2.2]; rfl) hI
        rw [valOfFinVec_getD (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m i hilt] at hg
        rw [hg]
        exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base + 1), hKI.1],
          by simp [envSet_ne _ (by omega : rH ≠ base + 1), hKI.2.1],
          by simp [envSet_ne _ (by omega : rR ≠ base + 1), hKI.2.2.1],
          by simp [envSet_ne _ (by omega : rK ≠ base + 1), hKI.2.2.2.1],
          by simp [envSet_ne _ (by omega : rB ≠ base + 1), hKI.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : rMVal ≠ base + 1), hKI.2.2.2.2.2]⟩,
          by simp [hI], by simp [row, aF],
          by simp [envSet_ne _ (by omega : rSwL ≠ base + 1), hSL0],
          by simp [envSet_ne _ (by omega : rSwR ≠ base + 1), hSR0],
          by simp [envSet_ne _ (by omega : rEnL ≠ base + 1), hEL0],
          by simp [envSet_ne _ (by omega : rEnR ≠ base + 1), hER0]⟩
      · rintro e hEq; subst hEq
        have hg := evalExpr_get e rMVal base (by rw [hKI.2.2.2.2.2]; rfl) hI
        rw [hg]; dsimp only; simp only [bitLen_valOfNat]
        have hsi : i.size ≤ M := le_trans (nat_size_mono' hi) (nat_size_le_self' M)
        have h1 : 2 * (1 + M * (2 + h * (2 * R + 8))) + 2 * (M + 2) ≤
            100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) := by
          have hh1 : h + 2 ≤ (h + 2) ^ 2 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ h + 2) (by decide : 1 ≤ 2)
          have hR1 : R + 2 ≤ (R + 2) ^ 3 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 3)
          have hA : h * (2 * R + 8) ≤ (h + 2) * (4 * (R + 2)) := Nat.mul_le_mul (by omega) (by omega)
          have hB : 2 + h * (2 * R + 8) ≤ 6 * ((h + 2) ^ 2 * (R + 2) ^ 3) := by
            have : (h + 2) * (4 * (R + 2)) = 4 * ((h + 2) * (R + 2)) := by ac_rfl
            have : (h + 2) * (R + 2) ≤ (h + 2) ^ 2 * (R + 2) ^ 3 := Nat.mul_le_mul hh1 hR1
            omega
          have hC : M * (2 + h * (2 * R + 8)) ≤ (M + 2) * (6 * ((h + 2) ^ 2 * (R + 2) ^ 3)) :=
            Nat.mul_le_mul (by omega) hB
          have hCeq : (M + 2) * (6 * ((h + 2) ^ 2 * (R + 2) ^ 3)) =
              6 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) := by ac_rfl
          have hMle : M + 2 ≤ (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 := by
            have : M + 2 ≤ (M + 2) * ((h + 2) ^ 2 * (R + 2) ^ 3) := Nat.le_mul_of_pos_right _ hHR_pos
            have hEq : (M + 2) * ((h + 2) ^ 2 * (R + 2) ^ 3) = (M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 :=
              (mul_assoc _ _ _).symm
            omega
          omega
        have h3 : 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) ≤ 100 * StepR := by
          calc 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3)
              = 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * 1) := by rw [mul_one]
            _ ≤ 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
                Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left _ hBK_pos)
            _ = 100 * StepR := by dsimp only [StepR]; ac_rfl
        have hblM' : (Val.arr (List.map (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) (List.ofFn m))).bitLen ≤
            1 + M * (2 + h * (2 * R + 8)) := hbl_m
        omega
    -- Stage 2: progExtractRow
    have hS2 : DetSpec (progExtractRow rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6))
        P1 (fun _ e' => P2 e') (fun _ => 100 * StepR) :=
      detSpec_weaken
        (progExtractRow_spec rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row)
        (fun _ h => ⟨h.1.2.1, h.1.2.2.2.2.1, h.2.2.1⟩)
        (fun e e' h hOut hfr => by
          have hfr' := frame_of_mods_finset4
            (progExtractRow_mods rH rB (base + 1) (base + 2) (base + 3) (base + 4) (base + 5) (base + 6)) hfr
          exact ⟨⟨⟨by rw [hfr' rM (by omega) (by omega) (by omega) (by omega) (by omega), h.1.1],
            by rw [hfr' rH (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.1],
            by rw [hfr' rR (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.2.1],
            by rw [hfr' rK (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.2.2.1],
            by rw [hfr' rB (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.2.2.2.1],
            by rw [hfr' rMVal (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.2.2.2.2]⟩,
            by rw [hfr' base (by omega) (by omega) (by omega) (by omega) (by omega), h.2.1],
            hOut.1, hOut.2.1, hOut.2.2.1, hOut.2.2.2⟩,
            by rw [hfr' rSwL (by omega) (by omega) (by omega) (by omega) (by omega), h.2.2.2.1],
            by rw [hfr' rSwR (by omega) (by omega) (by omega) (by omega) (by omega), h.2.2.2.2.1],
            by rw [hfr' rEnL (by omega) (by omega) (by omega) (by omega) (by omega), h.2.2.2.2.2.1],
            by rw [hfr' rEnR (by omega) (by omega) (by omega) (by omega) (by omega), h.2.2.2.2.2.2]⟩)
        (fun _ _ => by
          have h1 : R + 2 ≤ (R + 2) ^ 3 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ R + 2) (by decide : 1 ≤ 3)
          have h2 : B + 2 ≤ (B + 2) ^ 3 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ B + 2) (by decide : 1 ≤ 3)
          have hk1 : 1 ≤ (k + 2) ^ 2 := Nat.pow_pos (by omega)
          calc 50 * (h + 2) ^ 2 * (R + 2) * (B + 2)
              ≤ 100 * (h + 2) ^ 2 * (R + 2) * (B + 2) := by
                have h50 : 50 * ((h + 2) ^ 2 * (R + 2) * (B + 2)) ≤ 100 * ((h + 2) ^ 2 * (R + 2) * (B + 2)) := by omega
                simp only [mul_assoc] at h50 ⊢; exact h50
            _ = 100 * (1 * (h + 2) ^ 2 * (R + 2) * (B + 2) * 1) := by rw [one_mul, mul_one]; ac_rfl
            _ ≤ 100 * ((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2) :=
                Nat.mul_le_mul_left 100 (Nat.mul_le_mul
                  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h1) h2) hk1))
    -- Stage 3: progExtPerm (left)
    have hS3 : DetSpec (progExtPerm rK (base + 4) (base + 6) (base + 10))
        P2 (fun _ e' => P3 e') (fun _ => 500 * StepR) :=
      detSpec_weaken
        (progExtPerm_spec rK (base + 4) (base + 6) (base + 10)
          (by omega) (by omega) (by omega) (by omega) (by omega) hh fL)
        (fun _ h => ⟨h.1.1.2.2.2.1, h.1.2.2.2.2.1⟩)
        (fun e e' h hOut hfr => by
          have hfr' := frame_of_mods_Ico (progExtPerm_mods rK (base + 4) (base + 6) (base + 10)) hfr
          exact ⟨⟨hKeepExtFrame (fun r hr1 _ hb => hfr' r hr1 hb) h.1,
            by rw [hfr' rSwL (by omega) (by omega), h.2.1],
            by rw [hfr' rSwR (by omega) (by omega), h.2.2.1],
            by rw [hfr' rEnL (by omega) (by omega), h.2.2.2.1],
            by rw [hfr' rEnR (by omega) (by omega), h.2.2.2.2]⟩, hOut.1⟩)
        (fun _ _ => by
          have hB2 : B ^ 2 ≤ (B + 2) ^ 3 := le_trans (Nat.pow_le_pow_left (by omega) 2)
            (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
          have hk1 : k + 2 ≤ (k + 2) ^ 2 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ k + 2) (by decide : 1 ≤ 2)
          have h1 : B ^ 2 * (k + 2) ≤ (B + 2) ^ 3 * (k + 2) ^ 2 := Nat.mul_le_mul hB2 hk1
          calc 250 * B ^ 2 * (k + 2) = 250 * (1 * (B ^ 2 * (k + 2))) := by rw [one_mul]; ac_rfl
            _ ≤ 250 * (((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
                Nat.mul_le_mul_left 250 (Nat.mul_le_mul hMHR_pos h1)
            _ = 250 * StepR := by dsimp only [StepR]; ac_rfl
            _ ≤ 500 * StepR := by omega)
    -- Stage 4: progSetBenes (left)
    have hS4 : DetSpec (progSetBenes rK (base + 6) (base + 7) (base + 10))
        P3 (fun _ e' => P4 e') (fun _ => 18000 * StepR) :=
      detSpec_weaken
        (progSetBenes_spec rK (base + 6) (base + 7) (base + 10)
          (by omega) (by omega) (by omega) πL)
        (fun _ h => ⟨h.1.1.1.2.2.2.1, h.2⟩)
        (fun e e' h hOut hfr => by
          have hfr' := frame_of_mods_Ico (progSetBenes_mods rK (base + 6) (base + 7) (base + 10)) hfr
          exact ⟨⟨hKeepExtFrame (fun r _ hr2 hb => hfr' r hr2 hb) h.1.1,
            by rw [hfr' rSwL (by omega) (by omega), h.1.2.1],
            by rw [hfr' rSwR (by omega) (by omega), h.1.2.2.1],
            by rw [hfr' rEnL (by omega) (by omega), h.1.2.2.2.1],
            by rw [hfr' rEnR (by omega) (by omega), h.1.2.2.2.2]⟩, hOut⟩)
        (fun _ _ => by
          have h1 : B ^ 3 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          calc 18000 * B ^ 3 * (k + 2) ^ 2 = 18000 * (1 * (B ^ 3 * (k + 2) ^ 2)) := by rw [one_mul]; ac_rfl
            _ ≤ 18000 * (((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
                Nat.mul_le_mul_left 18000 (Nat.mul_le_mul hMHR_pos (Nat.mul_le_mul_right _ h1))
            _ = 18000 * StepR := by dsimp only [StepR]; ac_rfl)
    -- Stage 5: push swL
    have hS5 : DetSpec (.assign rSwL (.push (.var rSwL) (.var (base + 7))))
        P4 (fun _ e' => P5 e') (fun _ => 100 * StepR) := by
      refine detSpec_weaken (detSpec_assign rSwL (.push (.var rSwL) (.var (base + 7))) P4)
        (fun _ h => h) ?_ ?_
      · rintro e e' ⟨⟨hKE, hSL1, hSR1, hEL1, hER1⟩, hSw1⟩ rfl _
        have hp := evalExpr_push_var e rSwL (base + 7) (v := valOfSwI k (b.swL aF))
          (by rw [hSL1, valOfList_eq_arr]) hSw1
        have hpVal : (evalExpr e (.push (.var rSwL) (.var (base + 7)))).1 =
            valOfList (valOfSwI k) ((List.ofFn b.swL).take (i + 1)) := by
          rw [hp]; dsimp only
          exact congrArg Val.arr (valOfList_take_ofFn_succ (valOfSwI k) b.swL hilt)
        rw [hpVal]
        exact ⟨⟨⟨by simp [envSet_ne _ hSL_in.1.symm, hKE.1.1],
          by simp [envSet_ne _ hSL_in.2.1.symm, hKE.1.2.1],
          by simp [envSet_ne _ hSL_in.2.2.1.symm, hKE.1.2.2.1],
          by simp [envSet_ne _ hSL_in.2.2.2.1.symm, hKE.1.2.2.2.1],
          by simp [envSet_ne _ hSL_in.2.2.2.2.1.symm, hKE.1.2.2.2.2.1],
          by simp [envSet_ne _ hSL_in.2.2.2.2.2.symm, hKE.1.2.2.2.2.2]⟩,
          by simp [envSet_ne _ (by omega : base ≠ rSwL), hKE.2.1],
          by simp [envSet_ne _ (by omega : base + 2 ≠ rSwL), hKE.2.2.1],
          by simp [envSet_ne _ (by omega : base + 3 ≠ rSwL), hKE.2.2.2.1],
          by simp [envSet_ne _ (by omega : base + 4 ≠ rSwL), hKE.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : base + 5 ≠ rSwL), hKE.2.2.2.2.2]⟩,
          by simp,
          by simp [envSet_ne _ hOutDisj.1.symm, hSR1],
          by simp [envSet_ne _ hOutDisj.2.1.symm, hEL1],
          by simp [envSet_ne _ hOutDisj.2.2.1.symm, hER1]⟩
      · rintro e ⟨⟨_, hSL1, _, _, _⟩, hSw1⟩
        have hp := evalExpr_push_var e rSwL (base + 7) (v := valOfSwI k (b.swL aF))
          (by rw [hSL1, valOfList_eq_arr]) hSw1
        rw [← valOfList_eq_arr] at hp; rw [hp]; dsimp only
        have h1 : (valOfList (valOfSwI k) ((List.ofFn b.swL).take i)).bitLen ≤
            1 + M * (1 + 8 * (k + 1) * B) := hbl_swPref b.swL i hi
        have h2 : (valOfSwI k (b.swL aF)).bitLen ≤ 8 * (k + 1) * B := bitLen_valOfSwI_le k (b.swL aF)
        exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_left 2 h2)) hSwPushBd
    -- Stage 6: progExtPerm (right)
    have hS6 : DetSpec (progExtPerm rK (base + 5) (base + 6) (base + 10))
        P5 (fun _ e' => P6 e') (fun _ => 500 * StepR) :=
      detSpec_weaken
        (progExtPerm_spec rK (base + 5) (base + 6) (base + 10)
          (by omega) (by omega) (by omega) (by omega) (by omega) hh fR)
        (fun _ h => ⟨h.1.1.2.2.2.1, h.1.2.2.2.2.2⟩)
        (fun e e' h hOut hfr => by
          have hfr' := frame_of_mods_Ico (progExtPerm_mods rK (base + 5) (base + 6) (base + 10)) hfr
          exact ⟨⟨hKeepExtFrame (fun r hr1 _ hb => hfr' r hr1 hb) h.1,
            by rw [hfr' rSwL (by omega) (by omega), h.2.1],
            by rw [hfr' rSwR (by omega) (by omega), h.2.2.1],
            by rw [hfr' rEnL (by omega) (by omega), h.2.2.2.1],
            by rw [hfr' rEnR (by omega) (by omega), h.2.2.2.2]⟩, hOut.1⟩)
        (fun _ _ => by
          have hB2 : B ^ 2 ≤ (B + 2) ^ 3 := le_trans (Nat.pow_le_pow_left (by omega) 2)
            (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
          have hk1 : k + 2 ≤ (k + 2) ^ 2 := by
            simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ k + 2) (by decide : 1 ≤ 2)
          have h1 : B ^ 2 * (k + 2) ≤ (B + 2) ^ 3 * (k + 2) ^ 2 := Nat.mul_le_mul hB2 hk1
          calc 250 * B ^ 2 * (k + 2) = 250 * (1 * (B ^ 2 * (k + 2))) := by rw [one_mul]; ac_rfl
            _ ≤ 250 * (((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
                Nat.mul_le_mul_left 250 (Nat.mul_le_mul hMHR_pos h1)
            _ = 250 * StepR := by dsimp only [StepR]; ac_rfl
            _ ≤ 500 * StepR := by omega)
    -- Stage 7: progSetBenes (right)
    have hS7 : DetSpec (progSetBenes rK (base + 6) (base + 7) (base + 10))
        P6 (fun _ e' => P7 e') (fun _ => 18000 * StepR) :=
      detSpec_weaken
        (progSetBenes_spec rK (base + 6) (base + 7) (base + 10)
          (by omega) (by omega) (by omega) πR)
        (fun _ h => ⟨h.1.1.1.2.2.2.1, h.2⟩)
        (fun e e' h hOut hfr => by
          have hfr' := frame_of_mods_Ico (progSetBenes_mods rK (base + 6) (base + 7) (base + 10)) hfr
          exact ⟨⟨hKeepExtFrame (fun r _ hr2 hb => hfr' r hr2 hb) h.1.1,
            by rw [hfr' rSwL (by omega) (by omega), h.1.2.1],
            by rw [hfr' rSwR (by omega) (by omega), h.1.2.2.1],
            by rw [hfr' rEnL (by omega) (by omega), h.1.2.2.2.1],
            by rw [hfr' rEnR (by omega) (by omega), h.1.2.2.2.2]⟩, hOut⟩)
        (fun _ _ => by
          have h1 : B ^ 3 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          calc 18000 * B ^ 3 * (k + 2) ^ 2 = 18000 * (1 * (B ^ 3 * (k + 2) ^ 2)) := by rw [one_mul]; ac_rfl
            _ ≤ 18000 * (((M + 2) * (h + 2) ^ 2 * (R + 2) ^ 3) * ((B + 2) ^ 3 * (k + 2) ^ 2)) :=
                Nat.mul_le_mul_left 18000 (Nat.mul_le_mul hMHR_pos (Nat.mul_le_mul_right _ h1))
            _ = 18000 * StepR := by dsimp only [StepR]; ac_rfl)
    -- Stage 8: push swR
    have hS8 : DetSpec (.assign rSwR (.push (.var rSwR) (.var (base + 7))))
        P7 (fun _ e' => P8 e') (fun _ => 100 * StepR) := by
      refine detSpec_weaken (detSpec_assign rSwR (.push (.var rSwR) (.var (base + 7))) P7)
        (fun _ h => h) ?_ ?_
      · rintro e e' ⟨⟨hKE, hSL1, hSR1, hEL1, hER1⟩, hSw1⟩ rfl _
        have hp := evalExpr_push_var e rSwR (base + 7) (v := valOfSwI k (b.swR aF))
          (by rw [hSR1, valOfList_eq_arr]) hSw1
        have hpVal : (evalExpr e (.push (.var rSwR) (.var (base + 7)))).1 =
            valOfList (valOfSwI k) ((List.ofFn b.swR).take (i + 1)) := by
          rw [hp]; dsimp only
          exact congrArg Val.arr (valOfList_take_ofFn_succ (valOfSwI k) b.swR hilt)
        rw [hpVal]
        exact ⟨⟨⟨by simp [envSet_ne _ hSR_in.1.symm, hKE.1.1],
          by simp [envSet_ne _ hSR_in.2.1.symm, hKE.1.2.1],
          by simp [envSet_ne _ hSR_in.2.2.1.symm, hKE.1.2.2.1],
          by simp [envSet_ne _ hSR_in.2.2.2.1.symm, hKE.1.2.2.2.1],
          by simp [envSet_ne _ hSR_in.2.2.2.2.1.symm, hKE.1.2.2.2.2.1],
          by simp [envSet_ne _ hSR_in.2.2.2.2.2.symm, hKE.1.2.2.2.2.2]⟩,
          by simp [envSet_ne _ (by omega : base ≠ rSwR), hKE.2.1],
          by simp [envSet_ne _ (by omega : base + 2 ≠ rSwR), hKE.2.2.1],
          by simp [envSet_ne _ (by omega : base + 3 ≠ rSwR), hKE.2.2.2.1],
          by simp [envSet_ne _ (by omega : base + 4 ≠ rSwR), hKE.2.2.2.2.1],
          by simp [envSet_ne _ (by omega : base + 5 ≠ rSwR), hKE.2.2.2.2.2]⟩,
          by simp [envSet_ne _ hOutDisj.1, hSL1],
          by simp,
          by simp [envSet_ne _ hOutDisj.2.2.2.1.symm, hEL1],
          by simp [envSet_ne _ hOutDisj.2.2.2.2.1.symm, hER1]⟩
      · rintro e ⟨⟨_, _, hSR1, _, _⟩, hSw1⟩
        have hp := evalExpr_push_var e rSwR (base + 7) (v := valOfSwI k (b.swR aF))
          (by rw [hSR1, valOfList_eq_arr]) hSw1
        rw [← valOfList_eq_arr] at hp; rw [hp]; dsimp only
        have h1 : (valOfList (valOfSwI k) ((List.ofFn b.swR).take i)).bitLen ≤
            1 + M * (1 + 8 * (k + 1) * B) := hbl_swPref b.swR i hi
        have h2 : (valOfSwI k (b.swR aF)).bitLen ≤ 8 * (k + 1) * B := bitLen_valOfSwI_le k (b.swR aF)
        exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_left 2 h2)) hSwPushBd
    -- Stages 9–12 via `progBuildRouting_tail9_12`
    have c9 : DetSpec
        (.seq (progEnSet rR (base + 2) (base + 7) (base + 10))
          (.seq (.assign rEnL (.push (.var rEnL) (.var (base + 7))))
            (.seq (progEnSet rR (base + 3) (base + 7) (base + 10))
              (seqAssigns
                [(rEnR, .push (.var rEnR) (.var (base + 7))),
                 (base, .add (.var base) (.const 1))]))))
        P8 (fun _ e' => Inv e' ∧ V e' < V env) (fun _ => 403 * StepR) :=
      detSpec_weaken
        (progBuildRouting_tail9_12 rM rH rR rK rB rMVal rSwL rSwR rEnL rEnR base
          hM hH hR hK hB hMV hSL hSR hEL hER hEL_in hER_in hOutDisj hh m i hilt)
        (fun _ h => h)
        (fun _ e' _ ⟨hKI', hB', hSL', hSR', hEL', hER'⟩ _ =>
          ⟨⟨hKI', i + 1, by omega, hB', hSL', hSR', hEL', hER'⟩,
            by simp only [V, hB', hI, natOfVal_valOfNat]; omega⟩)
        (fun _ _ => le_rfl)
    -- Chain stages 1..8 onto c9
    have c8 := detSpec_seq_chain hS8 c9 (B := fun _ => 504 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c7 := detSpec_seq_chain hS7 c8 (B := fun _ => 18505 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c6 := detSpec_seq_chain hS6 c7 (B := fun _ => 19006 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c5 := detSpec_seq_chain hS5 c6 (B := fun _ => 19107 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c4 := detSpec_seq_chain hS4 c5 (B := fun _ => 37108 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c3 := detSpec_seq_chain hS3 c4 (B := fun _ => 37609 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c2 := detSpec_seq_chain hS2 c3 (B := fun _ => 37710 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    have c1 := detSpec_seq_chain hS1 c2 (B := fun _ => 40000 * StepR)
      (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by omega)
    exact c1 env rfl
  have hGuardBd : 5 * M + 17 ≤ 2 * StepR := by
    have h2 : 8 ≤ (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2 := by
      have ha : 4 ≤ (h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ h + 2) 2; omega
      have hb : 8 ≤ (R + 2) ^ 3 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ R + 2) 3; omega
      have hc : 8 ≤ (B + 2) ^ 3 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ B + 2) 3; omega
      have hd : 4 ≤ (k + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 2; omega
      have : 4 * 8 * 8 * 4 ≤ (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
      omega
    calc 5 * M + 17 ≤ 2 * ((M + 2) * 8) := by omega
      _ ≤ 2 * ((M + 2) * ((h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ h2)
      _ = 2 * StepR := by dsimp only [StepR]; simp only [mul_assoc]
  have hLoop := detSpec_while_uniform (eLt (.var base) (.var rM)) _ Inv V
    (fun _ => 40000 * StepR)
    (40002 * StepR)
    (5 * M + 17)
    hBody
    (by
      rintro env ⟨hKI, i, hi, hI, _, _, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rM hI hKI.1 hi
      have hsM := nat_size_le_self' M; omega)
    (by
      rintro env ⟨hKI, i, hi, hI, _, _, _, _⟩ _
      have hguard := evalExpr_eLt_nat_cost_le env base rM hI hKI.1 hi
      have hsM := nat_size_le_self' M; omega)
  refine detSpec_seq
    (detSpec_seqAssigns [(rSwL, .emptyArr), (rSwR, .emptyArr), (rEnL, .emptyArr), (rEnR, .emptyArr),
                         (base, .const 0)] _)
    hLoop ?_ ?_ ?_
  · rintro env env₁ hKI rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_cons_eq (evalExpr_emptyArr _), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    exact ⟨⟨by simp [envSet_ne _ (by omega : rM ≠ base), envSet_ne _ hER_in.1.symm,
        envSet_ne _ hEL_in.1.symm, envSet_ne _ hSR_in.1.symm, envSet_ne _ hSL_in.1.symm, hKI.1],
      by simp [envSet_ne _ (by omega : rH ≠ base), envSet_ne _ hER_in.2.1.symm,
        envSet_ne _ hEL_in.2.1.symm, envSet_ne _ hSR_in.2.1.symm, envSet_ne _ hSL_in.2.1.symm, hKI.2.1],
      by simp [envSet_ne _ (by omega : rR ≠ base), envSet_ne _ hER_in.2.2.1.symm,
        envSet_ne _ hEL_in.2.2.1.symm, envSet_ne _ hSR_in.2.2.1.symm, envSet_ne _ hSL_in.2.2.1.symm, hKI.2.2.1],
      by simp [envSet_ne _ (by omega : rK ≠ base), envSet_ne _ hER_in.2.2.2.1.symm,
        envSet_ne _ hEL_in.2.2.2.1.symm, envSet_ne _ hSR_in.2.2.2.1.symm, envSet_ne _ hSL_in.2.2.2.1.symm, hKI.2.2.2.1],
      by simp [envSet_ne _ (by omega : rB ≠ base), envSet_ne _ hER_in.2.2.2.2.1.symm,
        envSet_ne _ hEL_in.2.2.2.2.1.symm, envSet_ne _ hSR_in.2.2.2.2.1.symm, envSet_ne _ hSL_in.2.2.2.2.1.symm, hKI.2.2.2.2.1],
      by simp [envSet_ne _ (by omega : rMVal ≠ base), envSet_ne _ hER_in.2.2.2.2.2.symm,
        envSet_ne _ hEL_in.2.2.2.2.2.symm, envSet_ne _ hSR_in.2.2.2.2.2.symm, envSet_ne _ hSL_in.2.2.2.2.2.symm, hKI.2.2.2.2.2]⟩,
      0, Nat.zero_le M, by simp,
      by simp [envSet_ne _ (by omega : rSwL ≠ base), envSet_ne _ hOutDisj.2.2.1,
        envSet_ne _ hOutDisj.2.1, envSet_ne _ hOutDisj.1, valOfList],
      by simp [envSet_ne _ (by omega : rSwR ≠ base), envSet_ne _ hOutDisj.2.2.2.2.1,
        envSet_ne _ hOutDisj.2.2.2.1, valOfList],
      by simp [envSet_ne _ (by omega : rEnL ≠ base), envSet_ne _ hOutDisj.2.2.2.2.2, valOfList],
      by simp [envSet_ne _ (by omega : rEnR ≠ base), valOfList]⟩
  · rintro env env₁ env₂ _ _ ⟨⟨hKI, i, hi, hI, hSL1, hSR1, hEL1, hER1⟩, hcnd⟩ _ _
    have hnlt : ¬ i < M := by
      rw [(evalExpr_eLt_nat env₂ base rM hI hKI.1).1] at hcnd
      exact of_decide_eq_false hcnd
    have hiM : i = M := by omega
    subst hiM
    exact ⟨by rw [hSL1]; exact valOfList_take_ofFn_full (valOfSwI k) (mkDetPackedBank hh m).swL,
      by rw [hSR1]; exact valOfList_take_ofFn_full (valOfSwI k) (mkDetPackedBank hh m).swR,
      by rw [hEL1]; exact valOfList_take_ofFn_full valOfBits (mkDetPackedBank hh m).enL,
      by rw [hER1]; exact valOfList_take_ofFn_full valOfBits (mkDetPackedBank hh m).enR⟩
  · rintro env env₁ _ rfl _
    rw [evalAssigns_cons_eq (evalExpr_emptyArr env), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_cons_eq (evalExpr_emptyArr _), evalAssigns_cons_eq (evalExpr_emptyArr _),
      evalAssigns_singleton_eq (evalExpr_const_zero _)]
    simp only [V, envSet_self, natOfVal_valOfNat, Nat.sub_zero]
    have hLoopBd : M * (40002 * StepR) ≤ 40002 * ((M + 2) * StepR) := by
      calc M * (40002 * StepR) ≤ (M + 2) * (40002 * StepR) := Nat.mul_le_mul_right _ (by omega)
        _ = 40002 * ((M + 2) * StepR) := mul_left_comm _ _ _
    have hStepLe : StepR ≤ (M + 2) * StepR := Nat.le_mul_of_pos_left _ (by omega)
    have h11 : 11 ≤ 11 * ((M + 2) * StepR) := by have := le_trans hStepR_pos hStepLe; omega
    have hGoal : 45000 * (M + 2) ^ 2 * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2 =
        45000 * ((M + 2) * StepR) := by
      dsimp only [StepR]; rw [pow_two (M + 2)]; ac_rfl
    omega

/-- Parameterized deterministic `BitWhile` bank compiler taking `(C, qγ, pξ, qξ)`.
Reads `pairVal M h` from register `0` and writes `bankVal b` to register `1`.
Live registers: `2: M, 3: h, 4: R, 5: a, 6: k, 7: B, 8: pts, 9: cols,
10: mVal, 11: swL, 12: swR, 13: enL, 14: enR`; scratch starts at `16`. -/
def progBuildPackedBankCore (C qγ pξ qξ : ℕ) : DetProg :=
  .seq (seqAssigns [(2, .get (.var 0) (.const 0)), (3, .get (.var 0) (.const 1))])
    (.seq (progChooseR qγ 2 3 4 16)
      (.seq (progChooseA C 4 5 16)
        (.seq (progChooseK pξ qξ 4 6 7 16)
          (.seq (progBuildPts C 5 4 8 16)
            (.seq (progGreedyColorLeft 5 4 8 9 16)
              (.seq (progAllBlocks C 2 3 5 4 7 8 9 10 16)
                (.seq (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16)
                  (seqAssigns
                    [(1, .emptyArr),
                     (1, .push (.var 1) (.var 4)),
                     (1, .push (.var 1) (.var 6)),
                     (1, .push (.var 1) (.var 10)),
                     (1, .push (.var 1) (.var 11)),
                     (1, .push (.var 1) (.var 12)),
                     (1, .push (.var 1) (.var 13)),
                     (1, .push (.var 1) (.var 14))]))))))))

/-- **Complete single finite deterministic `BitWhile` compiler `progBuildPackedBank (θ : ℚ)`**
quantified BEFORE `(M, h)`. Reads `pairVal M h` from register `0` and writes `bankVal b`
to register `1`. -/
def progBuildPackedBank (θ : ℚ) : DetProg :=
  progBuildPackedBankCore (baseC θ) (gammaDen θ) (xiNum θ) (xiDen θ)

/-- Parameterized polynomial-time exponent core. -/
def bankCompileExpCore (C qγ qξ : ℕ) : ℕ :=
  200000000 * (qγ + 2) ^ 2 * (qξ + 2) ^ 2 * (C + 2) ^ 4 + 14

/-- Explicit polynomial-time exponent depending ONLY on `θ : ℚ`. -/
def bankCompileExp (θ : ℚ) : ℕ :=
  bankCompileExpCore (baseC θ) (gammaDen θ) (xiDen θ)

/-- Stage 9 of `progBuildPackedBank`: assemble `[R, k, m, swL, swR, enL, enR]` in register `1`
as `bankVal (mkDetPackedBank hh2k m)`. -/
private lemma progBuildPackedBank_stage9 {R M h k N : ℕ} (hh2k : h ≤ 2 ^ k)
    (m : Fin M → Fin h → Fin R × Fin R)
    (hM_le_N : M ≤ N) (hh_le_N : h ≤ N) (hR2_le : R + 2 ≤ 2 * (N + 2))
    (hk2_le : k + 2 ≤ 2 * (N + 2)) (hB2_le : 2 ^ k + 2 ≤ 4 * (N + 2)) :
    let b := mkDetPackedBank hh2k m
    DetSpec
      (seqAssigns
        [(1, .emptyArr),
         (1, .push (.var 1) (.var 4)),
         (1, .push (.var 1) (.var 6)),
         (1, .push (.var 1) (.var 10)),
         (1, .push (.var 1) (.var 11)),
         (1, .push (.var 1) (.var 12)),
         (1, .push (.var 1) (.var 13)),
         (1, .push (.var 1) (.var 14))])
      (fun env =>
        env 4 = valOfNat R ∧ env 6 = valOfNat k ∧
        env 10 = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m ∧
        env 11 = valOfFinVec (valOfSwI k) b.swL ∧ env 12 = valOfFinVec (valOfSwI k) b.swR ∧
        env 13 = valOfFinVec valOfBits b.enL ∧ env 14 = valOfFinVec valOfBits b.enR)
      (fun _ env' => env' 1 = bankVal b)
      (fun _ => 100000 * (N + 2) ^ 3) := by
  dsimp only
  set B := 2 ^ k
  let b := mkDetPackedBank hh2k m
  set packList : List (ℕ × Expr) :=
    [(1, .emptyArr),
     (1, .push (.var 1) (.var 4)),
     (1, .push (.var 1) (.var 6)),
     (1, .push (.var 1) (.var 10)),
     (1, .push (.var 1) (.var 11)),
     (1, .push (.var 1) (.var 12)),
     (1, .push (.var 1) (.var 13)),
     (1, .push (.var 1) (.var 14))]
  refine detSpec_weaken (detSpec_seqAssigns packList _) (fun _ h => h) ?_ ?_
  · rintro e e' ⟨hR1, hK1, hM1, hSL1, hSR1, hEL1, hER1⟩ rfl _
    set v1 := valOfNat R
    set v2 := valOfNat k
    set v3 := valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
    set v4 := valOfFinVec (valOfSwI k) b.swL
    set v5 := valOfFinVec (valOfSwI k) b.swR
    set v6 := valOfFinVec valOfBits b.enL
    set v7 := valOfFinVec valOfBits b.enR
    have hp1 := evalExpr_push_var (envSet e 1 (.arr [])) 1 4 (v := v1)
      (by rw [envSet_self]) (by rw [envSet_ne _ (by decide : (4 : ℕ) ≠ 1), hR1])
    rw [List.nil_append] at hp1
    set u1 := envSet (envSet e 1 (.arr [])) 1 (.arr [v1])
    have hp2 := evalExpr_push_var u1 1 6 (v := v2)
      (by dsimp only [u1]; rw [envSet_self]) (by dsimp only [u1]; rw [envSet_ne _ (by decide : (6 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (6 : ℕ) ≠ 1), hK1])
    simp only [List.cons_append, List.nil_append] at hp2
    set u2 := envSet u1 1 (.arr [v1, v2])
    have hp3 := evalExpr_push_var u2 1 10 (v := v3)
      (by dsimp only [u2]; rw [envSet_self]) (by dsimp only [u2, u1]; rw [envSet_ne _ (by decide : (10 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (10 : ℕ) ≠ 1), envSet_ne _ (by decide : (10 : ℕ) ≠ 1), hM1])
    simp only [List.cons_append, List.nil_append] at hp3
    set u3 := envSet u2 1 (.arr [v1, v2, v3])
    have hp4 := evalExpr_push_var u3 1 11 (v := v4)
      (by dsimp only [u3]; rw [envSet_self]) (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by decide : (11 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (11 : ℕ) ≠ 1), envSet_ne _ (by decide : (11 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (11 : ℕ) ≠ 1), hSL1])
    simp only [List.cons_append, List.nil_append] at hp4
    set u4 := envSet u3 1 (.arr [v1, v2, v3, v4])
    have hp5 := evalExpr_push_var u4 1 12 (v := v5)
      (by dsimp only [u4]; rw [envSet_self]) (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (12 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (12 : ℕ) ≠ 1), envSet_ne _ (by decide : (12 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (12 : ℕ) ≠ 1), envSet_ne _ (by decide : (12 : ℕ) ≠ 1), hSR1])
    simp only [List.cons_append, List.nil_append] at hp5
    set u5 := envSet u4 1 (.arr [v1, v2, v3, v4, v5])
    have hp6 := evalExpr_push_var u5 1 13 (v := v6)
      (by dsimp only [u5]; rw [envSet_self]) (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), hEL1])
    simp only [List.cons_append, List.nil_append] at hp6
    set u6 := envSet u5 1 (.arr [v1, v2, v3, v4, v5, v6])
    have hp7 := evalExpr_push_var u6 1 14 (v := v7)
      (by dsimp only [u6]; rw [envSet_self]) (by dsimp only [u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1), hER1])
    simp only [List.cons_append, List.nil_append] at hp7
    simp only [packList]
    rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2,
      evalAssigns_cons_eq hp3, evalAssigns_cons_eq hp4, evalAssigns_cons_eq hp5,
      evalAssigns_cons_eq hp6, evalAssigns_singleton_eq hp7]
    simp only [envSet_self, v1, v2, v3, v4, v5, v6, v7, bankVal, b, mkDetPackedBank]
  · rintro e ⟨hR1, hK1, hM1, hSL1, hSR1, hEL1, hER1⟩
    set v1 := valOfNat R
    set v2 := valOfNat k
    set v3 := valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
    set v4 := valOfFinVec (valOfSwI k) b.swL
    set v5 := valOfFinVec (valOfSwI k) b.swR
    set v6 := valOfFinVec valOfBits b.enL
    set v7 := valOfFinVec valOfBits b.enR
    have hp1 := evalExpr_push_var (envSet e 1 (.arr [])) 1 4 (v := v1)
      (by rw [envSet_self]) (by rw [envSet_ne _ (by decide : (4 : ℕ) ≠ 1), hR1])
    rw [List.nil_append] at hp1
    set u1 := envSet (envSet e 1 (.arr [])) 1 (.arr [v1])
    have hp2 := evalExpr_push_var u1 1 6 (v := v2)
      (by dsimp only [u1]; rw [envSet_self]) (by dsimp only [u1]; rw [envSet_ne _ (by decide : (6 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (6 : ℕ) ≠ 1), hK1])
    simp only [List.cons_append, List.nil_append] at hp2
    set u2 := envSet u1 1 (.arr [v1, v2])
    have hp3 := evalExpr_push_var u2 1 10 (v := v3)
      (by dsimp only [u2]; rw [envSet_self]) (by dsimp only [u2, u1]; rw [envSet_ne _ (by decide : (10 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (10 : ℕ) ≠ 1), envSet_ne _ (by decide : (10 : ℕ) ≠ 1), hM1])
    simp only [List.cons_append, List.nil_append] at hp3
    set u3 := envSet u2 1 (.arr [v1, v2, v3])
    have hp4 := evalExpr_push_var u3 1 11 (v := v4)
      (by dsimp only [u3]; rw [envSet_self]) (by dsimp only [u3, u2, u1]; rw [envSet_ne _ (by decide : (11 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (11 : ℕ) ≠ 1), envSet_ne _ (by decide : (11 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (11 : ℕ) ≠ 1), hSL1])
    simp only [List.cons_append, List.nil_append] at hp4
    set u4 := envSet u3 1 (.arr [v1, v2, v3, v4])
    have hp5 := evalExpr_push_var u4 1 12 (v := v5)
      (by dsimp only [u4]; rw [envSet_self]) (by dsimp only [u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (12 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (12 : ℕ) ≠ 1), envSet_ne _ (by decide : (12 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (12 : ℕ) ≠ 1), envSet_ne _ (by decide : (12 : ℕ) ≠ 1), hSR1])
    simp only [List.cons_append, List.nil_append] at hp5
    set u5 := envSet u4 1 (.arr [v1, v2, v3, v4, v5])
    have hp6 := evalExpr_push_var u5 1 13 (v := v6)
      (by dsimp only [u5]; rw [envSet_self]) (by dsimp only [u5, u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), envSet_ne _ (by decide : (13 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (13 : ℕ) ≠ 1), hEL1])
    simp only [List.cons_append, List.nil_append] at hp6
    set u6 := envSet u5 1 (.arr [v1, v2, v3, v4, v5, v6])
    have hp7 := evalExpr_push_var u6 1 14 (v := v7)
      (by dsimp only [u6]; rw [envSet_self]) (by dsimp only [u6, u5, u4, u3, u2, u1]; rw [envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1),
        envSet_ne _ (by decide : (14 : ℕ) ≠ 1), envSet_ne _ (by decide : (14 : ℕ) ≠ 1), hER1])
    simp only [packList]
    rw [evalAssigns_cons_eq (evalExpr_emptyArr e), evalAssigns_cons_eq hp1, evalAssigns_cons_eq hp2,
      evalAssigns_cons_eq hp3, evalAssigns_cons_eq hp4, evalAssigns_cons_eq hp5,
      evalAssigns_cons_eq hp6, evalAssigns_singleton_eq hp7]; dsimp only
    simp only [Val.bitLen_arr, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons]
    have hv1 : v1.bitLen ≤ 2 * (N + 2) := by
      simp only [v1, bitLen_valOfNat]; have := nat_size_le_self' R; omega
    have hv2 : v2.bitLen ≤ 2 * (N + 2) := by
      simp only [v2, bitLen_valOfNat]; have := nat_size_le_self' k; omega
    have hv3 : v3.bitLen ≤ 20 * (N + 2) ^ 3 := by
      have h1 := bitLen_valOfFinVec_le
        (enc := fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) (f := m)
        (B := 1 + h * (2 * R + 8)) (fun x => by
          have h2 := bitLen_valOfFinVec_le (enc := valOfEdge) (f := m x) (B := 2 * R + 7)
            (fun j => le_trans (bitLen_valOfEdge_le (m x j)) (by have := nat_size_le_self' R; omega))
          simpa only [show 1 + (2 * R + 7) = 2 * R + 8 by omega] using h2)
      have h2 : M * (1 + (1 + h * (2 * R + 8))) ≤ (N + 2) * (2 + (N + 2) * (4 * (N + 2) + 8)) :=
        Nat.mul_le_mul (by omega) (by
          have : h * (2 * R + 8) ≤ (N + 2) * (4 * (N + 2) + 8) := Nat.mul_le_mul (by omega) (by omega)
          omega)
      have h3 : 1 + (N + 2) * (2 + (N + 2) * (4 * (N + 2) + 8)) ≤ 20 * (N + 2) ^ 3 := by
        clear * -; ring_nf; omega
      exact le_trans h1 (by omega)
    have hvSw : ∀ f : Fin M → Bank.SwI k → Bool,
        (valOfFinVec (valOfSwI k) f).bitLen ≤ 100 * (N + 2) ^ 3 := by
      intro f
      have h1 := bitLen_valOfFinVec_le (enc := valOfSwI k) (f := f) (B := 8 * (k + 1) * B)
        (fun x => bitLen_valOfSwI_le k (f x))
      have h2 : 8 * (k + 1) * B ≤ 64 * (N + 2) ^ 2 := by
        calc 8 * (k + 1) * B ≤ 8 * (2 * (N + 2)) * (4 * (N + 2)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
          _ = 64 * (N + 2) ^ 2 := by ring
      have h3 : M * (1 + 8 * (k + 1) * B) ≤ (N + 2) * (1 + 64 * (N + 2) ^ 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h4 : 1 + (N + 2) * (1 + 64 * (N + 2) ^ 2) ≤ 100 * (N + 2) ^ 3 := by
        clear * -; ring_nf; omega
      exact le_trans h1 (by omega)
    have hvEn : ∀ f : Fin M → Fin R → Bool,
        (valOfFinVec valOfBits f).bitLen ≤ 20 * (N + 2) ^ 2 := by
      intro f
      have h1 := bitLen_valOfFinVec_le (enc := valOfBits) (f := f) (B := 1 + 4 * R)
        (fun x => bitLen_valOfBits_le (f x))
      have h2 : M * (1 + (1 + 4 * R)) ≤ (N + 2) * (2 + 8 * (N + 2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h3 : 1 + (N + 2) * (2 + 8 * (N + 2)) ≤ 20 * (N + 2) ^ 2 := by clear * -; ring_nf; omega
      exact le_trans h1 (by omega)
    have hv4 : v4.bitLen ≤ 100 * (N + 2) ^ 3 := hvSw b.swL
    have hv5 : v5.bitLen ≤ 100 * (N + 2) ^ 3 := hvSw b.swR
    have hv6 : v6.bitLen ≤ 20 * (N + 2) ^ 2 := hvEn b.enL
    have hv7 : v7.bitLen ≤ 20 * (N + 2) ^ 2 := hvEn b.enR
    have hN1 : N + 2 ≤ (N + 2) ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) (by decide : 1 ≤ 3)
    have hN2 : (N + 2) ^ 2 ≤ (N + 2) ^ 3 :=
      Nat.pow_le_pow_right (by omega : 1 ≤ N + 2) (by decide : 2 ≤ 3)
    omega

private lemma alg_pow_s7 (x y : ℕ) :
    1200 * ((5 * y ^ 2 * x ^ 2) * (4 * x ^ 2) * x ^ 3 * (64 * x ^ 6) * (4 * x)) * y ^ 2 =
      6144000 * (y ^ 4 * x ^ 14) := by ring

private lemma alg_pow_s8 (x : ℕ) :
    45000 * (x ^ 4 * (8 * x ^ 3) * (64 * x ^ 3) * (4 * x ^ 2)) = 92160000 * x ^ 12 := by ring

private lemma alg_18_pow3 (x : ℕ) : (2 * x) * (3 * x) ^ 2 = 18 * x ^ 3 := by ring

private lemma alg_1600_pow3 (x y : ℕ) : 50 * y * (2 * x) * (4 * x) ^ 2 = 1600 * (y * x ^ 3) := by ring

private lemma alg_720_pow4 (x y : ℕ) : 45 * (2 * x) ^ 2 * (2 * x) ^ 2 * y = 720 * (y * x ^ 4) := by ring

private lemma alg_10240_pow7 (x y : ℕ) : 80 * (2 * x) ^ 2 * (2 * x) ^ 5 * y = 10240 * (y * x ^ 7) := by ring

private lemma alg_4_sq (x y : ℕ) : (x * (2 * y)) ^ 2 = 4 * (x ^ 2 * y ^ 2) := by ring

/-- Stages 7–9 of `progBuildPackedBankCore` on abstract `(C, qγ, qξ, R, a, k, m)`:
blocks, Beneš routing, and `bankVal` assembly. -/
private lemma progBuildPackedBank_tail_core
    {C qγ qξ M h R a k : ℕ}
    (hCpos : 0 < C) (hM : 0 < M) (hh : 0 < h) (hRpos : 0 < R)
    (hRCa : R ≤ C ^ a) (hh2k : h ≤ 2 ^ k)
    (hM_le : M ≤ (allBlocks C a R (2 ^ k) h).length)
    (hR2_le : R + 2 ≤ 2 * (M * h + 2))
    (ha2_le : a + 2 ≤ 2 * (M * h + 2))
    (hk2_le : k + 2 ≤ 2 * (M * h + 2))
    (hB2_le : 2 ^ k + 2 ≤ 4 * (M * h + 2))
    (hNumCls_le : (2 * C) ^ a * 24 ^ a + 2 ≤ 5 * (C + 2) ^ 2 * (M * h + 2) ^ 2)
    (m : Fin M → Fin h → Fin R × Fin R)
    (hm_eq : m = bankOfBlocks C a R (2 ^ k) M h hRpos) :
    let N := M * h
    let B := 2 ^ k
    let Fθ := (qγ + 2) ^ 2 * (qξ + 2) ^ 2 * (C + 2) ^ 4
    let P14 := (N + 2) ^ 14
    DetSpec
      (.seq (progAllBlocks C 2 3 5 4 7 8 9 10 16)
        (.seq (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16)
          (seqAssigns
            [(1, .emptyArr),
             (1, .push (.var 1) (.var 4)),
             (1, .push (.var 1) (.var 6)),
             (1, .push (.var 1) (.var 10)),
             (1, .push (.var 1) (.var 11)),
             (1, .push (.var 1) (.var 12)),
             (1, .push (.var 1) (.var 13)),
             (1, .push (.var 1) (.var 14))])))
      (fun env =>
        (((((env 2 = valOfNat M ∧ env 3 = valOfNat h) ∧ env 4 = valOfNat R) ∧
          env 5 = valOfNat a) ∧ env 6 = valOfNat k ∧ env 7 = valOfNat B) ∧
          env 8 = valOfPts C a R) ∧ env 9 = valOfList valOfNat (greedyColorLeftList C a R))
      (fun _ env' => env' 1 = bankVal (mkDetPackedBank hh2k m))
      (fun _ => 109000000 * Fθ * P14) := by
  dsimp only
  set N := M * h
  set B := 2 ^ k
  let b := mkDetPackedBank hh2k m
  have hM_le_N : M ≤ N := Nat.le_mul_of_pos_right M hh
  have hh_le_N : h ≤ N := Nat.le_mul_of_pos_left h hM
  set P14 := (N + 2) ^ 14
  set Fθ := (qγ + 2) ^ 2 * (qξ + 2) ^ 2 * (C + 2) ^ 4
  have hPowMono : ∀ d ≤ 14, (N + 2) ^ d ≤ P14 := fun d hd =>
    Nat.pow_le_pow_right (by omega) hd
  have hFactorPos : 1 ≤ Fθ :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hP14_pos : 1 ≤ P14 := Nat.one_le_pow 14 _ (by omega)
  have hFP_pos : 1 ≤ Fθ * P14 := Nat.mul_pos hFactorPos hP14_pos
  let Q4 : (ℕ → Val) → Prop := fun env =>
    (((env 2 = valOfNat M ∧ env 3 = valOfNat h) ∧ env 4 = valOfNat R) ∧
      env 5 = valOfNat a) ∧ env 6 = valOfNat k ∧ env 7 = valOfNat B
  let Q6 : (ℕ → Val) → Prop := fun env =>
    (Q4 env ∧ env 8 = valOfPts C a R) ∧ env 9 = valOfList valOfNat (greedyColorLeftList C a R)
  let Q7 : (ℕ → Val) → Prop := fun env =>
    Q4 env ∧ env 10 = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m
  let Q8 : (ℕ → Val) → Prop := fun env =>
    env 4 = valOfNat R ∧ env 6 = valOfNat k ∧
    env 10 = valOfFinVec (fun row : Fin h → Fin R × Fin R => valOfFinVec valOfEdge row) m ∧
    env 11 = valOfFinVec (valOfSwI k) b.swL ∧ env 12 = valOfFinVec (valOfSwI k) b.swR ∧
    env 13 = valOfFinVec valOfBits b.enL ∧ env 14 = valOfFinVec valOfBits b.enR
  have hS7 : DetSpec (progAllBlocks C 2 3 5 4 7 8 9 10 16) Q6 (fun _ env' => Q7 env')
      (fun _ => 7000000 * Fθ * P14) :=
    detSpec_weaken
      (progAllBlocks_spec C 2 3 5 4 7 8 9 10 16 hCpos
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        M h a R B hh hRCa)
      (fun _ h => ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.2, h.1.1.1.1.2, h.1.1.2.2, h.1.2, h.2⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_Ico (progAllBlocks_mods C 2 3 5 4 7 8 9 10 16) hfr
        refine ⟨⟨⟨⟨⟨by rw [hfr' 2 (by omega) (by omega), h.1.1.1.1.1.1],
          by rw [hfr' 3 (by omega) (by omega), h.1.1.1.1.1.2]⟩,
          by rw [hfr' 4 (by omega) (by omega), h.1.1.1.1.2]⟩,
          by rw [hfr' 5 (by omega) (by omega), h.1.1.1.2]⟩,
          by rw [hfr' 6 (by omega) (by omega), h.1.1.2.1],
          by rw [hfr' 7 (by omega) (by omega), h.1.1.2.2]⟩, ?_⟩
        rw [hO, valOfList_take_allBlocks_eq_bankOfBlocks hRpos hh hM_le, ← hm_eq])
      (fun _ _ => by
        have hF : (C + 2) ^ 4 ≤ Fθ :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        have h1 : (2 * C) ^ a * 24 ^ a + 2 ≤ 5 * (C + 2) ^ 2 * (N + 2) ^ 2 := hNumCls_le
        have h2 : (a + 2) ^ 2 ≤ 4 * (N + 2) ^ 2 := by
          calc (a + 2) ^ 2 ≤ (2 * (N + 2)) ^ 2 := Nat.pow_le_pow_left ha2_le 2
            _ = 4 * (N + 2) ^ 2 := by rw [mul_pow]; rfl
        have h3 : (M + 2) * (h + 2) ^ 2 ≤ (N + 2) ^ 3 := by
          calc (M + 2) * (h + 2) ^ 2 ≤ (N + 2) * (N + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
            _ = (N + 2) ^ 3 := (pow_succ' (N + 2) 2).symm
        have h4 : (R + 2) ^ 6 ≤ 64 * (N + 2) ^ 6 := by
          calc (R + 2) ^ 6 ≤ (2 * (N + 2)) ^ 6 := Nat.pow_le_pow_left hR2_le 6
            _ = 64 * (N + 2) ^ 6 := by rw [mul_pow]; rfl
        calc 1200 * ((2 * C) ^ a * 24 ^ a + 2) * (a + 2) ^ 2 * (M + 2) * (h + 2) ^ 2 *
              (R + 2) ^ 6 * (B + 2) * (C + 2) ^ 2
            = 1200 * (((2 * C) ^ a * 24 ^ a + 2) * (a + 2) ^ 2 * ((M + 2) * (h + 2) ^ 2) *
                (R + 2) ^ 6 * (B + 2)) * (C + 2) ^ 2 := by ac_rfl
          _ ≤ 1200 * ((5 * (C + 2) ^ 2 * (N + 2) ^ 2) * (4 * (N + 2) ^ 2) * (N + 2) ^ 3 *
                (64 * (N + 2) ^ 6) * (4 * (N + 2))) * (C + 2) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1200
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hB2_le))
          _ = 6144000 * ((C + 2) ^ 4 * P14) := alg_pow_s7 (N + 2) (C + 2)
          _ ≤ 6144000 * (Fθ * P14) := Nat.mul_le_mul_left 6144000 (Nat.mul_le_mul_right _ hF)
          _ ≤ 7000000 * Fθ * P14 := by rw [mul_assoc 7000000 Fθ P14]; omega)
  have hS8 : DetSpec (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16) Q7 (fun _ env' => Q8 env')
      (fun _ => 100000000 * Fθ * P14) :=
    detSpec_weaken
      (progBuildRouting_spec 2 3 4 6 7 10 11 12 13 14 16
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hh2k m)
      (fun _ h => ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.2.1, h.1.2.2, h.2⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_finset4
          (progBuildRouting_mods 2 3 4 6 7 10 11 12 13 14 16) hfr
        exact ⟨by rw [hfr' 4 (by omega) (by omega) (by omega) (by omega) (by omega), h.1.1.1.2],
          by rw [hfr' 6 (by omega) (by omega) (by omega) (by omega) (by omega), h.1.2.1],
          by rw [hfr' 10 (by omega) (by omega) (by omega) (by omega) (by omega), h.2],
          hO.1, hO.2.1, hO.2.2.1, hO.2.2.2⟩)
      (fun _ _ => by
        have hP12 : (N + 2) ^ 12 ≤ P14 := hPowMono 12 (by omega)
        have h1 : (M + 2) ^ 2 * (h + 2) ^ 2 ≤ (N + 2) ^ 4 := by
          calc (M + 2) ^ 2 * (h + 2) ^ 2 ≤ (N + 2) ^ 2 * (N + 2) ^ 2 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
            _ = (N + 2) ^ 4 := by rw [← pow_add]
        have h2 : (R + 2) ^ 3 ≤ 8 * (N + 2) ^ 3 := by
          calc (R + 2) ^ 3 ≤ (2 * (N + 2)) ^ 3 := Nat.pow_le_pow_left hR2_le 3
            _ = 8 * (N + 2) ^ 3 := by rw [mul_pow]; rfl
        have h3 : (B + 2) ^ 3 ≤ 64 * (N + 2) ^ 3 := by
          calc (B + 2) ^ 3 ≤ (4 * (N + 2)) ^ 3 := Nat.pow_le_pow_left hB2_le 3
            _ = 64 * (N + 2) ^ 3 := by rw [mul_pow]; rfl
        have h4 : (k + 2) ^ 2 ≤ 4 * (N + 2) ^ 2 := by
          calc (k + 2) ^ 2 ≤ (2 * (N + 2)) ^ 2 := Nat.pow_le_pow_left hk2_le 2
            _ = 4 * (N + 2) ^ 2 := by rw [mul_pow]; rfl
        calc 45000 * (M + 2) ^ 2 * (h + 2) ^ 2 * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2
            = 45000 * (((M + 2) ^ 2 * (h + 2) ^ 2) * (R + 2) ^ 3 * (B + 2) ^ 3 * (k + 2) ^ 2) := by ac_rfl
          _ ≤ 45000 * ((N + 2) ^ 4 * (8 * (N + 2) ^ 3) * (64 * (N + 2) ^ 3) * (4 * (N + 2) ^ 2)) :=
              Nat.mul_le_mul_left 45000 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
          _ = 92160000 * (N + 2) ^ 12 := alg_pow_s8 (N + 2)
          _ ≤ 92160000 * (Fθ * P14) := Nat.mul_le_mul_left 92160000 (le_trans hP12 (Nat.le_mul_of_pos_left _ hFactorPos))
          _ ≤ 100000000 * Fθ * P14 := by rw [mul_assoc 100000000 Fθ P14]; omega)
  have hS9 : DetSpec
      (seqAssigns
        [(1, .emptyArr),
         (1, .push (.var 1) (.var 4)),
         (1, .push (.var 1) (.var 6)),
         (1, .push (.var 1) (.var 10)),
         (1, .push (.var 1) (.var 11)),
         (1, .push (.var 1) (.var 12)),
         (1, .push (.var 1) (.var 13)),
         (1, .push (.var 1) (.var 14))])
      Q8 (fun _ env' => env' 1 = bankVal b) (fun _ => 100000 * Fθ * P14) :=
    detSpec_weaken
      (progBuildPackedBank_stage9 hh2k m hM_le_N hh_le_N hR2_le hk2_le hB2_le)
      (fun _ h => h) (fun _ _ _ hp _ => hp)
      (fun _ _ => by
        have hP3 : (N + 2) ^ 3 ≤ P14 := hPowMono 3 (by omega)
        have hFP : P14 ≤ Fθ * P14 := Nat.le_mul_of_pos_left _ hFactorPos
        have h100k : 100000 * Fθ * P14 = 100000 * (Fθ * P14) := mul_assoc _ _ _
        omega)
  have c8 := detSpec_seq_chain hS8 hS9 (B := fun _ => 101000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 100000000 * Fθ * P14 = 100000000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 100000 * Fθ * P14 = 100000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 101000000 * Fθ * P14 = 101000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  exact detSpec_seq_chain hS7 c8 (B := fun _ => 109000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 7000000 * Fθ * P14 = 7000000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 101000000 * Fθ * P14 = 101000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 109000000 * Fθ * P14 = 109000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)

/-- End-to-end deterministic execution on abstract parameters `(C, qγ, pξ, qξ, R, a, k, m)`. -/
private lemma progBuildPackedBank_runs_core
    {C qγ pξ qξ M h R a k : ℕ}
    (hC2 : 2 ≤ C) (hqγ4 : 4 ≤ qγ) (hpξ : 0 < pξ) (hpqξ : pξ < qξ)
    (hM : 0 < M) (hh : 0 < h) (hR2 : 2 ≤ R) (hRpos : 0 < R)
    (hR_eq : R = chooseR qγ M h) (ha_eq : a = chooseA C R) (hk_eq : k = chooseK pξ qξ R)
    (hRCa : R ≤ C ^ a) (hh2k : h ≤ 2 ^ k)
    (hM_le : M ≤ (allBlocks C a R (2 ^ k) h).length)
    (hR2_le : R + 2 ≤ 2 * (M * h + 2))
    (ha2_le : a + 2 ≤ 2 * (M * h + 2))
    (hk2_le : k + 2 ≤ 2 * (M * h + 2))
    (hB2_le : 2 ^ k + 2 ≤ 4 * (M * h + 2))
    (hNumCls_le : (2 * C) ^ a * 24 ^ a + 2 ≤ 5 * (C + 2) ^ 2 * (M * h + 2) ^ 2)
    (m : Fin M → Fin h → Fin R × Fin R)
    (hm_eq : m = bankOfBlocks C a R (2 ^ k) M h hRpos) :
    BitWhile.Runs (progBuildPackedBankCore C qγ pξ qξ) (pairVal M h)
      (bankVal (mkDetPackedBank hh2k m))
      (polyBd (bankCompileExpCore C qγ qξ) (M * h)) := by
  set N := M * h
  set B := 2 ^ k
  have hCpos : 0 < C := by omega
  have hM_le_N : M ≤ N := Nat.le_mul_of_pos_right M hh
  have hh_le_N : h ≤ N := Nat.le_mul_of_pos_left h hM
  set P14 := (N + 2) ^ 14
  set Aθ := 200000000 * (qγ + 2) ^ 2 * (qξ + 2) ^ 2 * (C + 2) ^ 4
  have hPowMono : ∀ d ≤ 14, (N + 2) ^ d ≤ P14 := fun d hd =>
    Nat.pow_le_pow_right (by omega) hd
  set Fθ := (qγ + 2) ^ 2 * (qξ + 2) ^ 2 * (C + 2) ^ 4
  have hFactorPos : 1 ≤ Fθ :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hP14_pos : 1 ≤ P14 := Nat.one_le_pow 14 _ (by omega)
  have hScale : ∀ c₁ c₂ c₃ : ℕ,
      c₁ ≤ 2 → c₂ ≤ 2 → c₃ ≤ 4 →
      (qγ + 2) ^ c₁ * (qξ + 2) ^ c₂ * (C + 2) ^ c₃ ≤ Fθ := by
    intro c₁ c₂ c₃ h1 h2 h3
    exact Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) h1)
      (Nat.pow_le_pow_right (by omega) h2))
      (Nat.pow_le_pow_right (by omega) h3)
  let Q0 : (ℕ → Val) → Prop := fun env => env 0 = pairVal M h
  let Q1 : (ℕ → Val) → Prop := fun env => env 2 = valOfNat M ∧ env 3 = valOfNat h
  let Q2 : (ℕ → Val) → Prop := fun env => Q1 env ∧ env 4 = valOfNat R
  let Q3 : (ℕ → Val) → Prop := fun env => Q2 env ∧ env 5 = valOfNat a
  let Q4 : (ℕ → Val) → Prop := fun env => Q3 env ∧ env 6 = valOfNat k ∧ env 7 = valOfNat B
  let Q5 : (ℕ → Val) → Prop := fun env => Q4 env ∧ env 8 = valOfPts C a R
  let Q6 : (ℕ → Val) → Prop := fun env => Q5 env ∧ env 9 = valOfList valOfNat (greedyColorLeftList C a R)
  -- Stage 1: unpack (M, h)
  have hS1 : DetSpec (seqAssigns [(2, .get (.var 0) (.const 0)), (3, .get (.var 0) (.const 1))])
      Q0 (fun _ env' => Q1 env') (fun _ => 100 * Fθ * P14) := by
    refine detSpec_weaken (detSpec_seqAssigns _ Q0) (fun _ h => h) ?_ ?_
    · rintro e e' h0 rfl _
      have hg0 := evalExpr_get_zero' e 0 (by rw [h0]; rfl)
      have hget0 : ([valOfNat M, valOfNat h]).getD 0 (.int 0) = valOfNat M := rfl
      rw [hget0] at hg0
      have hg1 := evalExpr_get_one' (envSet e 2 (valOfNat M)) 0
        (by rw [envSet_ne _ (by decide : (0 : ℕ) ≠ 2), h0]; rfl)
      have hget1 : ([valOfNat M, valOfNat h]).getD 1 (.int 0) = valOfNat h := rfl
      rw [hget1] at hg1
      rw [evalAssigns_cons_eq hg0, evalAssigns_singleton_eq hg1]
      exact ⟨by simp, by simp⟩
    · rintro e h0
      have hg0 := evalExpr_get_zero' e 0 (by rw [h0]; rfl)
      have hget0 : ([valOfNat M, valOfNat h]).getD 0 (.int 0) = valOfNat M := rfl
      rw [hget0] at hg0
      have hg1 := evalExpr_get_one' (envSet e 2 (valOfNat M)) 0
        (by rw [envSet_ne _ (by decide : (0 : ℕ) ≠ 2), h0]; rfl)
      rw [evalAssigns_cons_eq hg0, evalAssigns_singleton_eq hg1]; dsimp only
      have hblP : (Val.arr [valOfNat M, valOfNat h]).bitLen ≤ 2 * N + 7 := by
        have h1 : (pairVal M h).bitLen = M.size + h.size + 7 := by simp [pairVal]; omega
        have hsM : M.size ≤ N := le_trans (nat_size_mono' hM_le_N) (nat_size_le_self' N)
        have hsh : h.size ≤ N := le_trans (nat_size_mono' hh_le_N) (nat_size_le_self' N)
        simpa [pairVal, valOfPair] using le_trans (le_of_eq h1) (by omega)
      have h0s : (0 : ℕ).size = 0 := by decide
      have h1s : (1 : ℕ).size = 1 := by decide
      simp only [bitLen_valOfNat]; rw [h0s, h1s]
      have hN1 : N + 2 ≤ P14 := by simpa only [pow_one] using hPowMono 1 (by omega)
      have hFP : P14 ≤ Fθ * P14 := Nat.le_mul_of_pos_left _ hFactorPos
      have h100 : 100 * Fθ * P14 = 100 * (Fθ * P14) := mul_assoc _ _ _
      omega
  -- Stage 2: progChooseR
  have hS2 : DetSpec (progChooseR qγ 2 3 4 16) Q1 (fun _ env' => Q2 env') (fun _ => 10000 * Fθ * P14) :=
    detSpec_weaken
      (progChooseR_spec qγ 2 3 4 16 hqγ4 (by omega) (by omega) (by omega) hM hh)
      (fun _ h => h)
      (fun e e' h hO hfr => by
        rw [← hR_eq] at hO
        have hfr' := frame_of_mods_Ico (progChooseR_mods qγ 2 3 4 16) hfr
        exact ⟨⟨by rw [hfr' 2 (by omega) (by omega), h.1],
          by rw [hfr' 3 (by omega) (by omega), h.2]⟩, hO⟩)
      (fun _ _ => by
        have hsN : N.size ≤ N := nat_size_le_self' N
        have hP : (N + 3) * (N.size + 5) ^ 2 ≤ 20 * (N + 2) ^ 3 := by
          have h1 : (N + 3) * (N + 5) ^ 2 ≤ 20 * (N + 2) ^ 3 := by
            have hA : N + 3 ≤ 2 * (N + 2) := by omega
            have hB : N + 5 ≤ 3 * (N + 2) := by omega
            calc (N + 3) * (N + 5) ^ 2 ≤ (2 * (N + 2)) * (3 * (N + 2)) ^ 2 :=
                  Nat.mul_le_mul hA (Nat.pow_le_pow_left hB 2)
              _ = 18 * (N + 2) ^ 3 := alg_18_pow3 (N + 2)
              _ ≤ 20 * (N + 2) ^ 3 := by omega
          have h2 : (N + 3) * (N.size + 5) ^ 2 ≤ (N + 3) * (N + 5) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
          omega
        have h3 : (N + 2) ^ 3 ≤ P14 := hPowMono 3 (by omega)
        have hF : (qγ + 2) ^ 2 ≤ Fθ := by
          have := hScale 2 0 0 le_rfl (by omega) (by omega); simpa [Fθ] using this
        calc 200 * (qγ + 2) ^ 2 * (N + 3) * (N.size + 5) ^ 2
            = 200 * (qγ + 2) ^ 2 * ((N + 3) * (N.size + 5) ^ 2) := mul_assoc _ _ _
          _ ≤ 200 * (qγ + 2) ^ 2 * (20 * P14) := Nat.mul_le_mul_left _ (by omega)
          _ = 4000 * ((qγ + 2) ^ 2 * P14) := by rw [show (4000 : ℕ) = 200 * 20 by rfl]; ac_rfl
          _ ≤ 4000 * (Fθ * P14) := Nat.mul_le_mul_left 4000 (Nat.mul_le_mul_right _ hF)
          _ ≤ 10000 * Fθ * P14 := by rw [mul_assoc 10000 Fθ P14]; omega)
  -- Stage 3: progChooseA
  have hS3 : DetSpec (progChooseA C 4 5 16) Q2 (fun _ env' => Q3 env') (fun _ => 1000 * Fθ * P14) :=
    detSpec_weaken
      (progChooseA_spec C 4 5 16 hC2 (by omega) (by omega) (by omega) hR2)
      (fun _ h => h.2)
      (fun e e' h hO hfr => by
        rw [← ha_eq] at hO
        have hfr' := frame_of_mods_Ico (progChooseA_mods C 4 5 16) hfr
        exact ⟨⟨⟨by rw [hfr' 2 (by omega) (by omega), h.1.1],
          by rw [hfr' 3 (by omega) (by omega), h.1.2]⟩,
          by rw [hfr' 4 (by omega) (by omega), h.2]⟩, hO⟩)
      (fun _ _ => by
        have hsR : R.size ≤ 2 * (N + 2) := le_trans (nat_size_le_self' R) (by omega)
        have hsC : C.size ≤ C := nat_size_le_self' C
        have hIn : 4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 40 ≤ 60 * (C + 2) * (N + 2) := by
          have h1 : (R.size + 3) * (C.size + 3) ≤ (3 * (N + 2)) * (2 * (C + 2)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : 4 * (R.size + 3) * (C.size + 3) ≤ 24 * ((C + 2) * (N + 2)) := by
            have := Nat.mul_le_mul_left 4 h1
            have h4eq : 4 * (3 * (N + 2) * (2 * (C + 2))) = 24 * ((C + 2) * (N + 2)) := by
              rw [show (24 : ℕ) = 4 * 3 * 2 by rfl]; ac_rfl
            have h4eq2 : 4 * ((R.size + 3) * (C.size + 3)) = 4 * (R.size + 3) * (C.size + 3) :=
              (mul_assoc _ _ _).symm
            omega
          have h3 : 12 * R.size + 40 ≤ 36 * ((C + 2) * (N + 2)) := by
            have : 12 * (2 * (N + 2)) + 40 ≤ 36 * ((C + 2) * (N + 2)) := by nlinarith
            omega
          linarith only [h2, h3, mul_assoc 60 (C + 2) (N + 2)]
        have hF : C + 2 ≤ Fθ := by
          have := hScale 0 0 1 (by omega) (by omega) (by omega); simpa [Fθ] using this
        have hP2 : (N + 2) ^ 2 ≤ P14 := hPowMono 2 (by omega)
        calc (R + 2) * (4 * (R.size + 3) * (C.size + 3) + 12 * R.size + 40)
            ≤ (2 * (N + 2)) * (60 * (C + 2) * (N + 2)) := Nat.mul_le_mul hR2_le hIn
          _ = 120 * ((C + 2) * (N + 2) ^ 2) := by rw [pow_two, show (120 : ℕ) = 2 * 60 by rfl]; ac_rfl
          _ ≤ 120 * (Fθ * P14) := Nat.mul_le_mul_left 120 (Nat.mul_le_mul hF hP2)
          _ ≤ 1000 * Fθ * P14 := by rw [mul_assoc 1000 Fθ P14]; omega)
  -- Stage 4: progChooseK
  have hS4 : DetSpec (progChooseK pξ qξ 4 6 7 16) Q3 (fun _ env' => Q4 env') (fun _ => 5000 * Fθ * P14) :=
    detSpec_weaken
      (progChooseK_spec pξ qξ 4 6 7 16 hpξ hpqξ (by omega) (by omega) (by omega) (by omega) hR2)
      (fun _ h => h.1.2)
      (fun e e' h hO hfr => by
        rw [← hk_eq] at hO
        have hfr' := frame_of_mods_Ico2 (progChooseK_mods pξ qξ 4 6 7 16) hfr
        exact ⟨⟨⟨⟨by rw [hfr' 2 (by omega) (by omega) (by omega), h.1.1.1],
          by rw [hfr' 3 (by omega) (by omega) (by omega), h.1.1.2]⟩,
          by rw [hfr' 4 (by omega) (by omega) (by omega), h.1.2]⟩,
          by rw [hfr' 5 (by omega) (by omega) (by omega), h.2]⟩, hO⟩)
      (fun _ _ => by
        have hsR : R.size + 4 ≤ 4 * (N + 2) := by have := nat_size_le_self' R; omega
        have hP3 : (N + 2) ^ 3 ≤ P14 := hPowMono 3 (by omega)
        have hF : (qξ + 2) ^ 2 ≤ Fθ := by
          have := hScale 0 2 0 (by omega) le_rfl (by omega); simpa [Fθ] using this
        calc 50 * (qξ + 2) ^ 2 * (R + 2) * (R.size + 4) ^ 2
            ≤ 50 * (qξ + 2) ^ 2 * (2 * (N + 2)) * (4 * (N + 2)) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hR2_le) (Nat.pow_le_pow_left hsR 2)
          _ = 1600 * ((qξ + 2) ^ 2 * (N + 2) ^ 3) := alg_1600_pow3 (N + 2) ((qξ + 2) ^ 2)
          _ ≤ 1600 * (Fθ * P14) := Nat.mul_le_mul_left 1600 (Nat.mul_le_mul hF hP3)
          _ ≤ 5000 * Fθ * P14 := by rw [mul_assoc 5000 Fθ P14]; omega)
  -- Stage 5: progBuildPts
  have hS5 : DetSpec (progBuildPts C 5 4 8 16) Q4 (fun _ env' => Q5 env') (fun _ => 2000 * Fθ * P14) :=
    detSpec_weaken
      (progBuildPts_spec C 5 4 8 16 hCpos (by omega) (by omega) (by omega) (by omega) (by omega) a R)
      (fun _ h => ⟨h.1.2, h.1.1.2⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_Ico (progBuildPts_mods C 5 4 8 16) hfr
        exact ⟨⟨⟨⟨⟨by rw [hfr' 2 (by omega) (by omega), h.1.1.1.1],
          by rw [hfr' 3 (by omega) (by omega), h.1.1.1.2]⟩,
          by rw [hfr' 4 (by omega) (by omega), h.1.1.2]⟩,
          by rw [hfr' 5 (by omega) (by omega), h.1.2]⟩,
          by rw [hfr' 6 (by omega) (by omega), h.2.1],
          by rw [hfr' 7 (by omega) (by omega), h.2.2]⟩, hO⟩)
      (fun _ _ => by
        have hP4 : (N + 2) ^ 4 ≤ P14 := hPowMono 4 (by omega)
        have hF : C + 2 ≤ Fθ := by
          have := hScale 0 0 1 (by omega) (by omega) (by omega); simpa [Fθ] using this
        calc 45 * (a + 2) ^ 2 * (R + 2) ^ 2 * (C + 2)
            ≤ 45 * (2 * (N + 2)) ^ 2 * (2 * (N + 2)) ^ 2 * (C + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_left 45 (Nat.pow_le_pow_left ha2_le 2))
                (Nat.pow_le_pow_left hR2_le 2))
          _ = 720 * ((C + 2) * (N + 2) ^ 4) := alg_720_pow4 (N + 2) (C + 2)
          _ ≤ 720 * (Fθ * P14) := Nat.mul_le_mul_left 720 (Nat.mul_le_mul hF hP4)
          _ ≤ 2000 * Fθ * P14 := by rw [mul_assoc 2000 Fθ P14]; omega)
  -- Stage 6: progGreedyColorLeft
  have hS6 : DetSpec (progGreedyColorLeft 5 4 8 9 16) Q5 (fun _ env' => Q6 env') (fun _ => 20000 * Fθ * P14) :=
    detSpec_weaken
      (progGreedyColorLeft_spec C 5 4 8 9 16 hCpos (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) a R)
      (fun _ h => ⟨h.1.1.2, h.1.1.1.2, h.2⟩)
      (fun e e' h hO hfr => by
        have hfr' := frame_of_mods_Ico (progGreedyColorLeft_mods 5 4 8 9 16) hfr
        exact ⟨⟨⟨⟨⟨⟨by rw [hfr' 2 (by omega) (by omega), h.1.1.1.1.1],
          by rw [hfr' 3 (by omega) (by omega), h.1.1.1.1.2]⟩,
          by rw [hfr' 4 (by omega) (by omega), h.1.1.1.2]⟩,
          by rw [hfr' 5 (by omega) (by omega), h.1.1.2]⟩,
          by rw [hfr' 6 (by omega) (by omega), h.1.2.1],
          by rw [hfr' 7 (by omega) (by omega), h.1.2.2]⟩,
          by rw [hfr' 8 (by omega) (by omega), h.2]⟩, hO⟩)
      (fun _ _ => by
        have hP7 : (N + 2) ^ 7 ≤ P14 := hPowMono 7 (by omega)
        have hF : (C + 2) ^ 2 ≤ Fθ := by
          have := hScale 0 0 2 (by omega) (by omega) (by omega); simpa [Fθ] using this
        calc 80 * (a + 2) ^ 2 * (R + 2) ^ 5 * (C + 2) ^ 2
            ≤ 80 * (2 * (N + 2)) ^ 2 * (2 * (N + 2)) ^ 5 * (C + 2) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left ha2_le 2))
                (Nat.pow_le_pow_left hR2_le 5))
          _ = 10240 * ((C + 2) ^ 2 * (N + 2) ^ 7) := alg_10240_pow7 (N + 2) ((C + 2) ^ 2)
          _ ≤ 10240 * (Fθ * P14) := Nat.mul_le_mul_left 10240 (Nat.mul_le_mul hF hP7)
          _ ≤ 20000 * Fθ * P14 := by rw [mul_assoc 20000 Fθ P14]; omega)
  -- Stages 7–9 via `progBuildPackedBank_tail_core`
  have hFP_pos : 1 ≤ Fθ * P14 := Nat.mul_pos hFactorPos hP14_pos
  have c7 : DetSpec
      (.seq (progAllBlocks C 2 3 5 4 7 8 9 10 16)
        (.seq (progBuildRouting 2 3 4 6 7 10 11 12 13 14 16)
          (seqAssigns
            [(1, .emptyArr),
             (1, .push (.var 1) (.var 4)),
             (1, .push (.var 1) (.var 6)),
             (1, .push (.var 1) (.var 10)),
             (1, .push (.var 1) (.var 11)),
             (1, .push (.var 1) (.var 12)),
             (1, .push (.var 1) (.var 13)),
             (1, .push (.var 1) (.var 14))])))
      Q6 (fun _ env' => env' 1 = bankVal (mkDetPackedBank hh2k m))
      (fun _ => 109000000 * Fθ * P14) :=
    progBuildPackedBank_tail_core (qγ := qγ) (qξ := qξ)
      hCpos hM hh hRpos hRCa hh2k hM_le hR2_le ha2_le hk2_le hB2_le hNumCls_le m hm_eq
  have c6 := detSpec_seq_chain hS6 c7 (B := fun _ => 110000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 20000 * Fθ * P14 = 20000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 109000000 * Fθ * P14 = 109000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 110000000 * Fθ * P14 = 110000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  have c5 := detSpec_seq_chain hS5 c6 (B := fun _ => 111000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 2000 * Fθ * P14 = 2000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 110000000 * Fθ * P14 = 110000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 111000000 * Fθ * P14 = 111000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  have c4 := detSpec_seq_chain hS4 c5 (B := fun _ => 112000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 5000 * Fθ * P14 = 5000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 111000000 * Fθ * P14 = 111000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 112000000 * Fθ * P14 = 112000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  have c3 := detSpec_seq_chain hS3 c4 (B := fun _ => 113000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 1000 * Fθ * P14 = 1000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 112000000 * Fθ * P14 = 112000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 113000000 * Fθ * P14 = 113000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  have c2 := detSpec_seq_chain hS2 c3 (B := fun _ => 114000000 * Fθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 10000 * Fθ * P14 = 10000 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 113000000 * Fθ * P14 = 113000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : 114000000 * Fθ * P14 = 114000000 * (Fθ * P14) := mul_assoc _ _ _
      omega)
  have c1 := detSpec_seq_chain hS1 c2 (B := fun _ => Aθ * P14)
    (fun _ _ _ _ _ hp _ => hp) (fun _ _ _ _ => by
      have h1 : 100 * Fθ * P14 = 100 * (Fθ * P14) := mul_assoc _ _ _
      have h2 : 114000000 * Fθ * P14 = 114000000 * (Fθ * P14) := mul_assoc _ _ _
      have h3 : Aθ * P14 = 200000000 * (Fθ * P14) := by dsimp only [Aθ, Fθ]; simp only [mul_assoc]
      omega)
  exact detSpec_to_runs c1 (by simp [Q0, initEnv]) (fun _ hp _ => hp) (by
    simpa only [bankCompileExpCore, Aθ, P14, polyBd] using mul_polyBd_le_polyBd Aθ 14 N)

/-- End-to-end deterministic execution and polynomial bit-cost theorem for `progBuildPackedBank θ`. -/
theorem progBuildPackedBank_runs (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {M h : ℕ} (hM : 0 < M) (hh : 0 < h)
    (hR2 : 2 ≤ chooseR (gammaDen θ) M h)
    (hh2k : h ≤ 2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h))
    (hM_le : M ≤ (allBlocks (baseC θ) (chooseA (baseC θ) (chooseR (gammaDen θ) M h))
      (chooseR (gammaDen θ) M h)
      (2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h)) h).length) :
    BitWhile.Runs (progBuildPackedBank θ) (pairVal M h)
      (bankVal (mkDetPackedBank hh2k (distBank θ M h)))
      (polyBd (bankCompileExp θ) (M * h)) := by
  have hC2 : 2 ≤ baseC θ := two_le_baseC θ
  have hqγ4 : 4 ≤ gammaDen θ := four_le_gammaDen θ
  have hpξ : 0 < xiNum θ := xiNum_pos hθ0
  have hpqξ : xiNum θ < xiDen θ := by
    have := xiNum_lt_den hθ0 hθ1; unfold xiDen; omega
  have hRpos : 0 < chooseR (gammaDen θ) M h := chooseR_pos (gammaDen θ) M h
  obtain ⟨_, hRCa, hCaCR⟩ := chooseA_bounds hC2 hR2
  have hR_le : chooseR (gammaDen θ) M h ≤ 2 * (M * h) + 2 := by
    have hqLo : Nat.sqrt (M * h) ≤ M * h := Nat.sqrt_le_self (M * h)
    have hdR : leastLe (Nat.sqrt (M * h) + 1)
        (fun d => decide ((Nat.sqrt (M * h) + 1) ^ (gammaDen θ - 1) ≤ d ^ gammaDen θ)) ≤
        Nat.sqrt (M * h) + 1 := leastLe_le _ _
    show Nat.sqrt (M * h) + 1 + leastLe (Nat.sqrt (M * h) + 1) _ ≤ 2 * (M * h) + 2
    omega
  have ha_le : chooseA (baseC θ) (chooseR (gammaDen θ) M h) ≤ chooseR (gammaDen θ) M h :=
    leastLe_le _ _
  have hk_le : chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h) ≤ chooseR (gammaDen θ) M h :=
    leastLe_le _ _
  have hB_le_2R : 2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h) ≤
      2 * chooseR (gammaDen θ) M h := by
    obtain ⟨_, hk_hi⟩ := chooseK_bounds hpξ hpqξ hR2
    have hR1 : (1 : ℝ) ≤ chooseR (gammaDen θ) M h := by exact_mod_cast (by omega : 1 ≤ chooseR (gammaDen θ) M h)
    have hpow : ((chooseR (gammaDen θ) M h : ℕ) : ℝ) ^ (1 - (xiNum θ : ℝ) / (xiDen θ : ℝ)) ≤
        ((chooseR (gammaDen θ) M h : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by
        have : 0 ≤ (xiNum θ : ℝ) / (xiDen θ : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith)
    rw [Real.rpow_one] at hpow
    have hreal : ((2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h) : ℕ) : ℝ) ≤
        ((2 * chooseR (gammaDen θ) M h : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hR2_le : chooseR (gammaDen θ) M h + 2 ≤ 2 * (M * h + 2) := by omega
  have ha2_le : chooseA (baseC θ) (chooseR (gammaDen θ) M h) + 2 ≤ 2 * (M * h + 2) := by omega
  have hk2_le : chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h) + 2 ≤ 2 * (M * h + 2) := by omega
  have hB2_le : 2 ^ chooseK (xiNum θ) (xiDen θ) (chooseR (gammaDen θ) M h) + 2 ≤ 4 * (M * h + 2) := by omega
  have hNumCls_le : (2 * baseC θ) ^ chooseA (baseC θ) (chooseR (gammaDen θ) M h) *
      24 ^ chooseA (baseC θ) (chooseR (gammaDen θ) M h) + 2 ≤
      5 * (baseC θ + 2) ^ 2 * (M * h + 2) ^ 2 := by
    have h1 := numCls_le_sq hθ0 hθ1 (chooseA (baseC θ) (chooseR (gammaDen θ) M h))
    have h2 : ((baseC θ) ^ chooseA (baseC θ) (chooseR (gammaDen θ) M h)) ^ 2 ≤
        (baseC θ * chooseR (gammaDen θ) M h) ^ 2 := Nat.pow_le_pow_left (le_of_lt hCaCR) 2
    have h3 : (baseC θ * chooseR (gammaDen θ) M h) ^ 2 ≤
        ((baseC θ + 2) * (2 * (M * h + 2))) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 2
    have h4 : ((baseC θ + 2) * (2 * (M * h + 2))) ^ 2 = 4 * ((baseC θ + 2) ^ 2 * (M * h + 2) ^ 2) :=
      alg_4_sq (baseC θ + 2) (M * h + 2)
    have h5 : 2 ≤ (baseC θ + 2) ^ 2 * (M * h + 2) ^ 2 := by
      have ha : 4 ≤ (baseC θ + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ baseC θ + 2) 2; omega
      have hb : 4 ≤ (M * h + 2) ^ 2 := by have := Nat.pow_le_pow_left (by omega : 2 ≤ M * h + 2) 2; omega
      have := Nat.mul_le_mul ha hb; omega
    have h5' : 5 * (baseC θ + 2) ^ 2 * (M * h + 2) ^ 2 = 5 * ((baseC θ + 2) ^ 2 * (M * h + 2) ^ 2) :=
      mul_assoc 5 ((baseC θ + 2) ^ 2) ((M * h + 2) ^ 2)
    omega
  exact progBuildPackedBank_runs_core hC2 hqγ4 hpξ hpqξ hM hh hR2 hRpos rfl rfl rfl
    hRCa hh2k hM_le hR2_le ha2_le hk2_le hB2_le hNumCls_le (distBank θ M h) (distBank_eq θ M h)

private lemma lemma51_of_bank {M h R k K₀ K kExp : ℕ} {q γ : ℝ}
    (prog : BitWhile.DetProg) (m : Fin M → Fin h → Fin R × Fin R)
    (hqnn : 0 ≤ q) (hK0K : K₀ ≤ K) (hK : 37 * K₀ + 8 ≤ K)
    (hQR : q ≤ (R : ℝ)) (hRhi : (R : ℝ) ≤ (1 + (K₀ : ℝ) * q ^ (-γ)) * q)
    (hh2k : h ≤ 2 ^ k) (hk_cost : (k + 1) * 2 ^ k ≤ K₀ * R)
    (hisBank : Bank.IsBank m)
    (hinjL : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hinjR : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k)
    (hrun : BitWhile.Runs prog (pairVal M h) (bankVal (mkDetPackedBank hh2k m)) (polyBd kExp (M * h))) :
    ∃ b : PackedBank M h,
      BitWhile.Runs prog (pairVal M h) (bankVal b) (polyBd kExp (M * h)) ∧
      q ≤ (b.R : ℝ) ∧
      (b.R : ℝ) ≤ (1 + (K : ℝ) * q ^ (-γ)) * q ∧
      Bank.IsBank b.m ∧
      ∀ w : ℕ, 0 < w → b.Routed w K := by
  refine ⟨mkDetPackedBank hh2k m, hrun, hQR, ?_, hisBank,
    fun w hw => mkDetPackedBank_routed hh2k hisBank hk_cost hK hinjL hinjR w hw⟩
  have hK0_le : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0K
  have hpow : 0 ≤ q ^ (-γ) := Real.rpow_nonneg hqnn _
  have h1 : (1 + (K₀ : ℝ) * q ^ (-γ)) * q ≤ (1 + (K : ℝ) * q ^ (-γ)) * q :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK0_le hpow)) hqnn
  exact le_trans hRhi h1

/-- **Unconditional Lemma 6.2 (deterministic polynomial-time packing and routing, Section 6.4).** -/
theorem lemma51DetStatement : Lemma51DetStatement := by
  intro θ hθ0 hθ1
  obtain ⟨γ, K₀, hγ, hK₀, hspec⟩ := distBank_spec θ hθ0 hθ1
  refine ⟨progBuildPackedBank θ, bankCompileExp θ, 37 * K₀ + 8, γ, by omega, hγ, ?_⟩
  intro M h hM hh q hQ hhQ
  have hK0_le : (K₀ : ℝ) ≤ ((37 * K₀ + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ 37 * K₀ + 8)
  obtain ⟨hQR, hRhi, hh2k, hk_cost, hM_le, hisBank, hinjL, hinjR⟩ :=
    hspec M h hM hh (le_trans hK0_le hQ) hhQ
  have hR2 : 2 ≤ chooseR (gammaDen θ) M h := by
    have h2K : (2 : ℝ) ≤ ((37 * K₀ + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 37 * K₀ + 8)
    have h2R : (2 : ℝ) ≤ (chooseR (gammaDen θ) M h : ℝ) := le_trans h2K (le_trans hQ hQR)
    exact_mod_cast h2R
  exact lemma51_of_bank (progBuildPackedBank θ) (distBank θ M h) (Real.sqrt_nonneg _)
    (by omega) le_rfl hQR hRhi hh2k hk_cost hisBank hinjL hinjR
    (progBuildPackedBank_runs θ hθ0 hθ1 hM hh hR2 hh2k hM_le)

/-- **Unconditional `PackingStatement`** derived directly from the deterministic Lemma 6.2 compiler. -/
theorem packingStatement_of_lemma51Det : PackingStatement :=
  packingStatement_of_lemma51Det_aux lemma51DetStatement

/-- **Deterministic constructive upgrade of `Bank.exists_routed_bank`** for every real `0 < θ < 1`,
exhibiting ONE finite `BitWhile.DetProg` outputting the encoded `PackedBank` in polynomial bit time. -/
theorem exists_routed_bank_det (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (a : BitWhile.DetProg) (k : ℕ) (Q₀ γ A : ℝ) (C : ℕ), 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - θ) →
        ∃ (b : PackedBank M h) (hh : h ≤ 2 ^ b.k),
          BitWhile.Runs a (pairVal M h) (bankVal b) (polyBd k (M * h)) ∧
          Real.sqrt ((M : ℝ) * h) ≤ b.R ∧
          (b.R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          Bank.IsBank b.m ∧ Bank.BatchW.Tests b.m (b.router hh) ∧
          Bank.BatchW.ancN (b.router hh).k b.R ≤ C * b.R :=
  exists_routed_bank_det_of_lemma51Det lemma51DetStatement θ hθ0 hθ1

/-- **Exact signature of `Bank.exists_routed_bank`**, proved unconditionally from the
deterministic Lemma 6.2 compiler (`exists_routed_bank_det`). -/
theorem exists_routed_bank_of_det (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (Q₀ γ A : ℝ) (C : ℕ), 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - θ) →
        ∃ (R : ℕ) (m : Fin M → Fin h → Fin R × Fin R) (rt : Bank.Router R h),
          Real.sqrt ((M : ℝ) * h) ≤ R ∧
          (R : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          Bank.IsBank m ∧ Bank.BatchW.Tests m rt ∧ Bank.BatchW.ancN rt.k R ≤ C * R := by
  obtain ⟨_, _, Q₀, γ, A, C, hγ, hA, hspec⟩ := exists_routed_bank_det θ hθ0 hθ1
  refine ⟨Q₀, γ, A, C, hγ, hA, fun M h hM hh hQ hhQ => ?_⟩
  obtain ⟨b, hh2k, -, hQR, hRhi, hisBank, htests, hanc⟩ := hspec M h hM hh hQ hhQ
  exact ⟨b.R, b.m, b.router hh2k, hQR, hRhi, hisBank, htests, hanc⟩

end FullBankCompiler

end Graded.BankDet
