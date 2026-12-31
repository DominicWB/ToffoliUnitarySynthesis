import GradedSynthesis.Algo.ChainX
import GradedSynthesis.Algo.Compile

/-!
# Soundness of the explicit circuit (Theorem 2.2)

The circuit returned by the compiler of Theorem 2.2 for program descriptions `xs` is the
amplified word `cAmp` (Lemma 9.2) around **one explicit selection circuit**: the selection
circuit `Level.RtSel.selS` of the programs `xs (progIdx y)` (label width `k + 1`), with the
explicit interface (`Round.eDataX`, `Round.ωX`) and the temporaries numbered by their ranks.

* `eTX`, `selX N p xs`: the numbering of the temporaries and the selection circuit;
* `selX_spec`: it is elementary, implements the coherent selection with modes of the programs
  of `KX` and satisfies the bounds of Eqs. (43)–(44) with the constant of `KX`;
* **`soundAt_selX`**: for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary and a scale `c̃ ∈ [(1 − ρ) 2s, 2s]` and programs accepted along the
  residual chain started at `initT p c̃ M`, the amplified word of `selX N p xs` is sound
  (`SoundAt`): logical unitary `ampOf KX N p xs`, the bounds of Eqs. (5)–(7) at `ℓ = p`, and
  full-output error at most `2^{−p}` for every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 16384

namespace Graded

namespace Algo

open Upper Round Level

/-- **The numbering of the temporaries of the root** by their ranks. -/
noncomputable def eTX (n L : ℕ) :
    RtSel.TWRt n L ≃ Fin (Fintype.card (RtSel.TWRt n L)) :=
  Rk.eqvOfCard Rk.card_eq_fintypeCard

/-- **The selection circuit of the compiler** for the programs `xs`: the explicit selection
circuit of the programs `xs (progIdx y)` on the label width `k + 1`. -/
noncomputable def selX (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    Circ (SelW KX N p ⊕ Fin (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)))) :=
  RtSel.selS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N)) (ωX (hlN N)) (kOf p + 1)
    (fun y => xs (Block.progIdx y)) (eTX _ _)

/-- **The selection circuit of the compiler is a selection circuit of `KX`**: elementary,
implementing the coherent selection with modes of the programs `xs (progIdx y)`, with the
bounds of Eqs. (43)–(44) and the constant of `KX`. -/
theorem selX_spec (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    (selX N p xs).Elem ∧
    Implements (selX N p xs) (cleanEmb (SelW KX N p)
        (Fin (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)))))
      (modeSelect (L := kOf p + 1) fun y => KX.unit (xs (Block.progIdx y))) ∧
    ((selX N p xs).tofCount : ℝ) ≤ KX.C *
      (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))) ∧
    (Fintype.card (SelW KX N p ⊕
        Fin (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)))) : ℝ) ≤
      KX.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))) ∧
    ((Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1)) +
        (selX N p xs).opCount : ℕ) : ℝ) ≤ KX.C *
      (((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ (kOf p + 1) /
       Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ (kOf p + 1))) := by
  obtain ⟨hE, himp, -, -, -⟩ := RtSel.selS_spec (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
    (ωX (hlN N)) (kOf p + 1) (fun y => xs (Block.progIdx y)) (eTX _ _)
  obtain ⟨h1, h2, h3⟩ := CselX_spec (Fin (qOf N)) (hlN N) (eDataX _ (hlN N)) (ωX (hlN N))
    (kOf p + 1) (fun y => xs (Block.progIdx y)) (eTX _ _)
  have hC : CselX ≤ KX.C := le_max_right _ _
  have hx1 : (0 : ℝ) ≤ 2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1)) := by
    positivity
  have hx2 : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ (kOf p + 1) /
      Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ (kOf p + 1)) := by
    have := logb_pos_two_add (Fintype.card (Fin (qOf N))) (kOf p + 1)
    positivity
  refine ⟨hE, ?_, h1.trans (mul_le_mul_of_nonneg_right hC hx1),
    h2.trans (mul_le_mul_of_nonneg_right hC hx1), h3.trans (mul_le_mul_of_nonneg_right hC hx2)⟩
  have hfam : (fun y : Bits (Fin (kOf p + 1)) => KX.unit (xs (Block.progIdx y))) = fun y =>
      liftOp (eIfaceS (Fin (qOf N)) (eDataX _ (hlN N)) (ωX (hlN N)))
        (decU (hlN N) (Depth.kk (Fintype.card (Fin (qOf N))) + 1) (xs (Block.progIdx y))) :=
    funext fun y => finCoreX_unit walshFam absSupply_walshFam _ (hlN N) (xs (Block.progIdx y))
  rw [hfam]
  exact himp

/-- **Soundness of the circuit of the compiler** (Section 9, Theorem 2.2): for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary and a scale
`c̃ ∈ [(1 − ρ) 2s, 2s]` and programs of `KX` accepted along the residual chain started at
`initT p c̃ M`, the amplified word of the explicit selection circuit `selX N p xs` is sound. -/
theorem soundAt_selX {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : 1 ≤ p)
    {ct : ℝ} (hct1 : (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * Precision.sAmp) ≤ ct)
    (hct2 : ct ≤ 2 * Precision.sAmp)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (xs : ℕ → KX.Desc (Fin (qOf N)))
    (hacc : Accepted KX N p (initT p ct M) xs) :
    SoundAt KX (Kup (KX.toScheme selectFor_KX)) p M U₀ xs
      (Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1))) (selX N p xs) := by
  obtain ⟨hE, himp, htof, hwid, hops⟩ := selX_spec N p xs
  exact soundAt_of_accepted KX selectFor_KX hN hp hct1 hct2 hU₀ hM₀ xs hacc _ (selX N p xs)
    hE himp htof hwid hops

end Algo

end Graded
