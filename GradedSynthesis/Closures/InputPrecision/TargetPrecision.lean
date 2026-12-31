import GradedSynthesis.Closures.InputPrecision.WordLayouts

/-!
# Precision of the target matrices (part (i))

At a matrix `A` at height `h + 1` we draw a pair of bases, calculate all the targets
`T_{ij} = (Q_L A Q_R†)_{ij} / α` of Eq. (240) and, if the pair fails a test, start again
from the same `A`. A `History` records every pair of bases that was tried at every matrix,
including the rejected ones, and `targetCalc` is the calculation of all the targets for such a
history, starting from the numerators of the root over the denominator `2^{p₀}`.

`targets_exact` gives the exact values, for the rejected pairs as well, and `targets_bits` bounds
the number of bits of every binary number formed by `p₀ + O((k + 1) n_d²)`. The bound does not
depend on the number of trials.
-/

open Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded.Paper.BlockPrecision

local notation "ℤ[i]" => GaussianInt

open Round Depth Sec5

/-! ### A list of calculations -/

/-- The same calculation for every element of a list. -/
def Calc.list {α β : Type} (f : α → Calc β) : List α → Calc (List β)
  | [] => pure []
  | a :: as => do
      let b ← f a
      let bs ← Calc.list f as
      pure (b :: bs)

lemma Calc.fits_list {α β : Type} {b : ℕ} {f : α → Calc β} (h : ∀ a, (f a).Fits b) :
    ∀ as, (Calc.list f as).Fits b
  | [] => Calc.fits_pure _ _
  | a :: as => (h a).bind ((Calc.fits_list h as).bind (Calc.fits_pure _ _))

lemma Calc.list_out {α β : Type} (f : α → Calc β) :
    ∀ as, (Calc.list f as).out = as.map fun a => (f a).out
  | [] => rfl
  | a :: as => by
    change (f a).out :: (Calc.list f as).out = _
    rw [Calc.list_out f as]; rfl

/-! ### The targets of one pair of bases -/

section Down

variable {l : ℕ} {P : ℕ → Type} (W : WordBases l P)

/-- The additional fractional bits of two changes of basis at height `h + 1`:
`2 · 8 n_d log z`. -/
def growth (l h : ℕ) : ℕ := 8 * tW l * (uB l h + bB l h)

/-- **The recorded calculation of the targets of one pair of bases**, Eq. (240): two
changes of basis, then the multiplication by `1/α = 4D/s = 2^{jc + 2}`, and the division into
blocks. -/
def targetsC (h : ℕ) (hh : h < kk l + 1) (e : ℕ) (p : P h)
    (A : GMat (Ix (shp l) (h + 1)) (Ix (shp l) (h + 1))) :
    Calc (Cell (shp l) h → GMat (Ix (shp l) h) (Ix (shp l) h)) := do
  let X ← changeC e (W.layers h hh p).enc (8 * tW l) (W.layers h hh p).left
    (W.layers h hh p).right A
  let Y ← emit (e + growth l h) (((2 ^ (jcL l h + 2) : ℤ) : ℤ[i]) • X)
  pure fun c => Matrix.of fun x y => Y (c.1, x) (c.2, y)

/-- **One pair of bases**: exact targets, and the bits used. -/
lemma targetsC_spec (hl : 4095 ≤ l) (h : ℕ) (hh : h < kk l + 1) {e k b : ℕ} (p : P h)
    {A : GMat (Ix (shp l) (h + 1)) (Ix (shp l) (h + 1))} (hA : Bd (2 ^ k) A)
    (he : e + growth l h ≤ b) (hk : 2 * growth l h + k + (jcL l h + 2) ≤ b) :
    (∀ c, val (e + growth l h) ((targetsC W h hh e p A).out c) =
        Round.tgt (alS l) (W.node h p) (val e A) c) ∧
      (targetsC W h hh e p A).Fits b ∧
      ∀ c, Bd (2 ^ (2 * growth l h + k + (jcL l h + 2))) ((targetsC W h hh e p A).out c) := by
  obtain ⟨v1, f1, b1⟩ := changeC_spec (e := e) (b := b) (W.layers h hh p).enc (8 * tW l)
    (W.layers h hh p).left (W.layers h hh p).right hA he
    (by have : 2 * (8 * tW l * (uB l h + bB l h)) = 2 * growth l h := rfl
        omega)
  set X := (changeC e (W.layers h hh p).enc (8 * tW l) (W.layers h hh p).left
    (W.layers h hh p).right A).out with hX
  have hY : Bd (2 ^ (2 * growth l h + k + (jcL l h + 2)))
      (((2 ^ (jcL l h + 2) : ℤ) : ℤ[i]) • X) := by
    intro x y
    have h2 : (0 : ℤ) ≤ 2 ^ (jcL l h + 2) := by positivity
    rw [Matrix.smul_apply, smul_eq_mul, Zsqrtd.re_smul, Zsqrtd.im_smul, abs_mul, abs_mul,
      abs_of_nonneg h2, pow_add 2 (2 * growth l h + k), mul_comm (2 ^ (2 * growth l h + k) : ℤ)]
    exact ⟨mul_le_mul_of_nonneg_left (b1 x y).1 h2, mul_le_mul_of_nonneg_left (b1 x y).2 h2⟩
  refine ⟨fun c => ?_, f1.bind ((emit_fits he (hY.mono (pow_le_pow_right₀ (by norm_num) hk))).bind
    (Calc.fits_pure _ _)), fun c x y => hY (c.1, x) (c.2, y)⟩
  have e1 : val (e + growth l h) ((targetsC W h hh e p A).out c) =
      blkOf (val (e + growth l h) (((2 ^ (jcL l h + 2) : ℤ) : ℤ[i]) • X)) c := rfl
  have e2 : ((alS l h : ℝ) : ℂ)⁻¹ = (2 : ℂ) ^ (jcL l h + 2) := by
    rw [alS_eq hl h, _root_.one_div_pow]; push_cast; rw [one_div, inv_inv]
  rw [e1, val_smul, map_intCast, Round.tgt, W.node_V h hh p, W.node_W h hh p, e2, ← v1]
  push_cast
  rfl

/-! ### All the matrices of the recursion -/

/-- **The history of the choices of bases** below a matrix at height `h`: the pairs that were
rejected, the pair that was accepted, and the history of every block. -/
abbrev History (l : ℕ) (P : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | h + 1 => List (P h) × P h × (Cell (shp l) h → History l P h)

/-- The numerators of all the targets: at each matrix those of the rejected pairs, and those below
the accepted pair; at a leaf the numerators of its target. -/
abbrev Targets (l : ℕ) : ℕ → Type
  | 0 => GMat (Ix (shp l) 0) (Ix (shp l) 0)
  | h + 1 => List (Cell (shp l) h → GMat (Ix (shp l) h) (Ix (shp l) h)) ×
      (Cell (shp l) h → Targets l h)

/-- The calculation of all the targets below a matrix with numerators `A` over `2^e`. -/
def descendC : (h : ℕ) → h ≤ kk l + 1 → ℕ → History l P h →
    GMat (Ix (shp l) h) (Ix (shp l) h) → Calc (Targets l h)
  | 0, _, _, _, A => pure A
  | h + 1, hh, e, H, A => do
      let R ← Calc.list (fun p => targetsC W h hh e p A) H.1
      let T ← targetsC W h hh e H.2.1 A
      let D ← Calc.pi fun c => descendC h (Nat.le_of_succ_le hh) (e + growth l h) (H.2.2 c) (T c)
      pure (R, D)

/-- **The calculation of the targets from the root**, whose numerators over the denominator `2^{p₀}`
are `M`. -/
def targetCalc (p₀ : ℕ) (H : History l P (kk l + 1))
    (M : GMat (Ix (shp l) (kk l + 1)) (Ix (shp l) (kk l + 1))) : Calc (Targets l (kk l + 1)) := do
  let A ← emit p₀ M
  descendC W (kk l + 1) le_rfl p₀ H A

/-- **The numbers calculated are the targets of Eq. (240)**: for every rejected pair and
for the accepted pair at every matrix, and so on down to the leaves. -/
def IsTargets : (h : ℕ) → ℕ → History l P h → Mat (shp l) h → Targets l h → Prop
  | 0, e, _, A, T => val e T = A
  | h + 1, e, H, A, T =>
      List.Forall₂ (fun p X => ∀ c, val (e + growth l h) (X c) = Round.tgt (alS l) (W.node h p) A c)
        H.1 T.1 ∧
      ∀ c, IsTargets h (e + growth l h) (H.2.2 c) (Round.tgt (alS l) (W.node h H.2.1) A c) (T.2 c)

lemma growth_le (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    2 * growth l h + (jcL l h + 2) ≤ 34 * (l + 1) ^ 2 := by
  have h1 := CompileV3.uB_add_bB_le_l hl hh
  have h2 : jcL l h ≤ uB l h := by
    have := hc_add_jc hl h
    have h3 : uu l (kk l - h) = uB l h := rfl
    omega
  have h3 : growth l h ≤ 16 * (l + 1) * l := by
    unfold growth tW
    calc 8 * (2 * (l + 1)) * (uB l h + bB l h) ≤ 8 * (2 * (l + 1)) * l := by gcongr
      _ = 16 * (l + 1) * l := by ring
  nlinarith

lemma descendC_spec (hl : 4095 ≤ l) : ∀ (h : ℕ) (hh : h ≤ kk l + 1) (e k b : ℕ) (H : History l P h)
    (A : GMat (Ix (shp l) h) (Ix (shp l) h)), Bd (2 ^ k) A →
      e + h * (34 * (l + 1) ^ 2) ≤ b → k + h * (34 * (l + 1) ^ 2) ≤ b →
      IsTargets W h e H (val e A) (descendC W h hh e H A).out ∧ (descendC W h hh e H A).Fits b
  | 0, _, _, _, _, _, _, _, _, _ => ⟨rfl, Calc.fits_pure _ _⟩
  | h + 1, hh, e, k, b, H, A, hA, he, hk => by
    have hg := growth_le hl (Nat.lt_of_succ_le hh)
    have e1 : (h + 1) * (34 * (l + 1) ^ 2) = h * (34 * (l + 1) ^ 2) + 34 * (l + 1) ^ 2 := by ring
    rw [e1] at he hk
    have key := fun p => targetsC_spec W hl h hh (e := e) (k := k) (b := b) p hA (by omega)
      (by omega)
    have ih := fun c => descendC_spec hl h (Nat.le_of_succ_le hh) (e + growth l h)
      (2 * growth l h + k + (jcL l h + 2)) b (H.2.2 c) _ ((key H.2.1).2.2 c) (by omega) (by omega)
    refine ⟨⟨?_, fun c => ?_⟩, ?_⟩
    · change List.Forall₂ _ H.1 (Calc.list (fun p => targetsC W h hh e p A) H.1).out
      rw [Calc.list_out, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun p _ => (key p).1
    · have := (ih c).1
      rw [(key H.2.1).1 c] at this
      exact this
    · exact (Calc.fits_list (fun p => (key p).2.1) _).bind ((key H.2.1).2.1.bind
        ((Calc.fits_pi fun c => (ih c).2).bind (Calc.fits_pure _ _)))

/-- **Part (i) for any bases that are words in sign layers.** For every history, including all the
rejected pairs, the numbers calculated are the targets of Eq. (240) and every binary
number formed has at most `p₀ + 36 (k + 1) n_d²` bits. -/
theorem targetCalc_spec (hl : 4095 ≤ l) (p₀ : ℕ)
    (M : GMat (Ix (shp l) (kk l + 1)) (Ix (shp l) (kk l + 1))) (hM : ‖val p₀ M‖ ≤ 1)
    (H : History l P (kk l + 1)) :
    IsTargets W (kk l + 1) p₀ H (val p₀ M) (targetCalc W p₀ H M).out ∧
      ∀ w ∈ (targetCalc W p₀ H M).log, w.bits ≤ p₀ + 36 * ((kk l + 1) * (l + 1) ^ 2) := by
  have hB := bd_of_norm hM
  obtain ⟨h1, h2⟩ := descendC_spec W hl (kk l + 1) le_rfl p₀ p₀
    (p₀ + (kk l + 1) * (34 * (l + 1) ^ 2)) H M hB le_rfl le_rfl
  refine ⟨h1, fun w hw => ?_⟩
  have hf : (targetCalc W p₀ H M).Fits (p₀ + (kk l + 1) * (34 * (l + 1) ^ 2)) :=
    (emit_fits (by omega) (hB.mono (pow_le_pow_right₀ (by norm_num) (by omega)))).bind h2
  have h3 := hf.bits_le hw
  have h4 : 1 ≤ (kk l + 1) * (l + 1) ^ 2 := Nat.mul_pos (by omega) (by positivity)
  have h5 : (kk l + 1) * (34 * (l + 1) ^ 2) = 34 * ((kk l + 1) * (l + 1) ^ 2) := by ring
  omega

end Down

end Graded.Paper.BlockPrecision
