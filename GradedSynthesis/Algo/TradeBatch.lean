import GradedSynthesis.Algo.TradeX
import GradedSynthesis.Precision.BatchTree

/-!
# The batched selection circuit of the compiler at every precision (Proposition E.1)

Proposition E.1 bounds the width at every precision by selecting the `P = 2^{k+1}` programs in
batches of `2^b = min(P, d²)` programs (`Batch.bOf`). Here the batched selection is one explicit
circuit, built from the selection circuits of the compiler (`Level.RtSel.selS` with the explicit
interface, as in `selX`) on the label width `b`:

* `RX N`, `t0X N L`, **`selL N L F`**, `selL_spec`: the selection circuit of the family `F` on `L`
  label bits and its bounds (Eqs. (43)–(44) at the label width `L`); `selX N p xs` is
  `selL N (kOf p + 1)` of the programs `xs (progIdx y)` (`selX_eq_selL`);
* `jOf N p = kOf p + 1 − b`, `tBat N p`, **`batX N p xs`**: the batch tree (`Batch.bsel`) of
  depth `jOf N p` over the label width `kOf p + 1` with the leaves `selL N b`, for the
  programs `xs (progIdx y)` read once through the program index of the label;
  `tBat_eq`: its `2 jOf + t0X N b` temporaries;
* **`batX_spec`**: it is elementary and implements the coherent selection with modes of the
  programs `xs (progIdx y)`, the selection of `selX`, on all its `2^{jOf}` batches with one set
  of shared temporaries;
* **`tradeData_batX`**: the witness of its amplified word has the resource data
  `Batch.TradeData` of the batched circuit, with the batch width `bOf N p`;
* **`tradeAt_batX`**: from the full-output error at `U₀` and at every unitary compatible with the
  input (the same for every selection circuit of the logical unitary `ampOf KX N p xs`), the
  amplified word of `batX N p xs` satisfies `TradeAt` with the constant `Kup`: the bounds of
  Appendix E, Eqs. (E15)–(E17) and error at most `2^{−p}` for every unitary within `2^{−p−6}` of `M`;
  `tradeAt_batX_of_soundAt`: the same from the soundness of any selection circuit.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 16384

namespace Graded

namespace Algo

namespace X

open Round Upper Level Batch

/-! ### The leaves -/

/-- The target wires of the selection: the data and the program work register. -/
abbrev RX (N : ℕ) : Type := Fin (qOf N) ⊕ Fin (wN KX N)

/-- The temporaries of the selection circuit on `L` label bits. -/
noncomputable abbrev t0X (N L : ℕ) : ℕ :=
  Fintype.card (RtSel.TWRt (Fintype.card (Fin (qOf N))) L)

/-- **The selection circuit of the family `F` on `L` label bits**, with the explicit interface
and the temporaries numbered by their ranks (Proposition 3.1(ii), Section 7.5). -/
noncomputable def selL (N L : ℕ) (F : Bits (Fin L) → KX.Desc (Fin (qOf N))) :
    Circ (PS L (RX N) ⊕ Fin (t0X N L)) :=
  RtSel.selS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N)) (ωX (hlN N)) L F (eTX _ _)

/-- The selection circuit of the compiler is the selection circuit of the programs read
through the program index of the label. -/
lemma selX_eq_selL (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    selX N p xs = selL N (kOf p + 1) fun y => xs (Block.progIdx y) := rfl

/-- **The selection circuit on `L` label bits**: elementary, implementing the coherent selection
with modes of the family, with the bounds of Eqs. (43)–(44) at the label width `L` and the
constant of `KX`. -/
theorem selL_spec (N L : ℕ) (F : Bits (Fin L) → KX.Desc (Fin (qOf N))) :
    (selL N L F).Elem ∧
    Implements (selL N L F) (cleanEmb (PS L (RX N)) (Fin (t0X N L)))
      (modeSelect fun y => KX.unit (F y)) ∧
    ((selL N L F).tofCount : ℝ) ≤
      KX.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ L)) ∧
    (Fintype.card (PS L (RX N) ⊕ Fin (t0X N L)) : ℝ) ≤
      KX.C * (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ L)) ∧
    ((t0X N L + (selL N L F).opCount : ℕ) : ℝ) ≤ KX.C *
      (((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ L /
       Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ L)) := by
  obtain ⟨hE, himp, -, -, -⟩ := RtSel.selS_spec (Fin (qOf N)) (hlN N) (eDataX _ (hlN N))
    (ωX (hlN N)) L F (eTX _ _)
  obtain ⟨h1, h2, h3⟩ := CselX_spec (Fin (qOf N)) (hlN N) (eDataX _ (hlN N)) (ωX (hlN N))
    L F (eTX _ _)
  have hC : CselX ≤ KX.C := le_max_right _ _
  have hx1 : (0 : ℝ) ≤ 2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ L) := by
    positivity
  have hx2 : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ L /
      Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ L) := by
    have := logb_pos_two_add (Fintype.card (Fin (qOf N))) L
    positivity
  refine ⟨hE, ?_, h1.trans (mul_le_mul_of_nonneg_right hC hx1),
    h2.trans (mul_le_mul_of_nonneg_right hC hx1), h3.trans (mul_le_mul_of_nonneg_right hC hx2)⟩
  have hfam : (fun y : Bits (Fin L) => KX.unit (F y)) = fun y =>
      liftOp (eIfaceS (Fin (qOf N)) (eDataX _ (hlN N)) (ωX (hlN N)))
        (decU (hlN N) (Depth.kk (Fintype.card (Fin (qOf N))) + 1) (F y)) :=
    funext fun y => finCoreX_unit walshFam absSupply_walshFam _ (hlN N) (F y)
  rw [hfam]
  exact himp

/-! ### The batched selection -/

/-- **The depth of the batch tree**: `kOf p + 1 − b`, `b = bOf N p`. -/
def jOf (N p : ℕ) : ℕ := kOf p + 1 - bOf N p

lemma bOf_add_jOf (N p : ℕ) : bOf N p + jOf N p = kOf p + 1 := by
  have := bOf_le N p
  unfold jOf
  omega

/-- The temporaries of the batched selection. -/
noncomputable def tBat (N p : ℕ) : ℕ := tL (t0X N) (jOf N p) (kOf p + 1)

/-- The batched selection has the temporaries of one batch and two masked mode bits per level. -/
lemma tBat_eq (N p : ℕ) : tBat N p = 2 * jOf N p + t0X N (bOf N p) := by
  have h := bOf_add_jOf N p
  unfold tBat
  rw [tL_eq _ (by omega), show kOf p + 1 - jOf N p = bOf N p by omega]

/-- **The batched selection circuit of the programs `xs`**: the batch tree of depth `jOf N p`
over the label width `kOf p + 1`, with the selection circuits of the batches of `2^{bOf N p}`
programs as leaves, for the programs `xs (progIdx y)`. -/
noncomputable def batX (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    Circ (SelW KX N p ⊕ Fin (tBat N p)) :=
  bsel (t0X N) (selL N) (jOf N p) (kOf p + 1) fun y => xs (Block.progIdx y)

/-- **The batched selection is a selection circuit of the programs**: elementary and
implementing the coherent selection with modes of the programs `xs (progIdx y)`. -/
theorem batX_spec (N p : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N))) :
    (batX N p xs).Elem ∧
    Implements (batX N p xs) (cleanEmb (SelW KX N p) (Fin (tBat N p)))
      (modeSelect (L := kOf p + 1) fun y => KX.unit (xs (Block.progIdx y))) :=
  bsel_spec (t0X N) (selL N) KX.unit (fun L F => ⟨(selL_spec N L F).1, (selL_spec N L F).2.1⟩)
    (jOf N p) (kOf p + 1) _

/-- **The resource data of the batched circuit**: the witness of the amplified word of `batX`
has the data `Batch.TradeData` with the batch width `bOf N p`. -/
theorem tradeData_batX {N p : ℕ} {U₀ : Matrix (Fin N) (Fin N) ℂ}
    (xs : ℕ → KX.Desc (Fin (qOf N)))
    (hU : Implements (Amp.cAmp (batX N p xs)) (Amp.EG (Fin (qOf N)) (wN KX N) (kOf p) (tBat N p))
      (ampOf KX N p xs))
    (hD : DiamondLE (ampOf KX N p xs * dataEmb N (qOf N) (AncW KX N p))
      (dataEmb N (qOf N) (AncW KX N p) * U₀) ((1 / 2 : ℝ) ^ p)) :
    TradeData (KX.toScheme selectFor_KX) N p (witOf KX U₀ xs (tBat N p) (batX N p xs) hU hD) := by
  have hbj := bOf_add_jOf N p
  have hc := bsel_counts (t0X N) (selL N) (bOf N p)
    (T := Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (bOf N p))
    (G := Batch.gB (KX.toScheme selectFor_KX) (Fin (qOf N)) (bOf N p))
    (fun F => (selL_spec N (bOf N p) F).2.2.1)
    (fun F => by
      have h := (selL_spec N (bOf N p) F).2.2.2.2
      have h0 : ((selL N (bOf N p) F).opCount : ℝ) ≤
          ((t0X N (bOf N p) + (selL N (bOf N p) F).opCount : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ (t0X N (bOf N p) : ℝ) := Nat.cast_nonneg _
        linarith
      exact h0.trans h)
    (jOf N p) (kOf p + 1) (fun y => xs (Block.progIdx y)) hbj
  have hj : jOf N p = kOf p + 1 - bOf N p := rfl
  rw [hj] at hc
  obtain ⟨hT, hO⟩ := hc
  refine ⟨tBat N p, batX N p xs, ⟨hT, ?_, hO⟩, rfl, rfl, ?_,
    GradedWitness.prepCount_le_width _⟩
  · -- the temporaries of one batch and two masked mode bits per level
    have h1 : (t0X N (bOf N p) : ℝ) ≤
        Batch.tB (KX.toScheme selectFor_KX) (Fin (qOf N)) (bOf N p) := by
      have h := (selL_spec N (bOf N p) fun _ => xs 0).2.2.2.1
      have h2 : t0X N (bOf N p) ≤ Fintype.card (PS (bOf N p) (RX N) ⊕ Fin (t0X N (bOf N p))) := by
        rw [Fintype.card_sum, Fintype.card_fin]
        exact Nat.le_add_left _ _
      exact (Nat.cast_le.2 h2).trans h
    rw [tBat_eq]
    push_cast
    rw [hj]
    linarith
  · exact witOf_width KX U₀ xs (tBat N p) (batX N p xs) hU hD

/-- **Proposition E.1 at the batched circuit**: from the full-output error at `U₀` and at every
unitary compatible with the input, the amplified word of the batched selection `batX N p xs`
satisfies `TradeAt` with the constant `Kup` of the scheme of `KX`. -/
theorem tradeAt_batX {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p) {M U₀ : Matrix (Fin N) (Fin N) ℂ}
    (xs : ℕ → KX.Desc (Fin (qOf N)))
    (hD : DiamondLE (ampOf KX N p xs * dataEmb N (qOf N) (AncW KX N p))
      (dataEmb N (qOf N) (AncW KX N p) * U₀) ((1 / 2 : ℝ) ^ p))
    (hall : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (ampOf KX N p xs * dataEmb N (qOf N) (AncW KX N p))
        (dataEmb N (qOf N) (AncW KX N p) * U) ((1 / 2 : ℝ) ^ p)) :
    TradeAt KX (Kup (KX.toScheme selectFor_KX)) p M U₀ xs (tBat N p) (batX N p xs) := by
  obtain ⟨hE, hI⟩ := batX_spec N p xs
  have hU : Implements (Amp.cAmp (batX N p xs))
      (Amp.EG (Fin (qOf N)) (wN KX N) (kOf p) (tBat N p)) (ampOf KX N p xs) :=
    Amp.implements_cAmp hI
  obtain ⟨h1, h2, h3⟩ := trade_bounds_of_data _ hN hp _ (tradeData_batX xs hU hD)
  exact ⟨hU, hD, Amp.elem_cAmp hE, h1, h2, h3, hall⟩

/-- **Proposition E.1 at the batched circuit, from soundness**: if any selection circuit of the
programs `xs` is sound (`SoundAt`), the amplified word of the batched selection of the same
programs satisfies `TradeAt`. -/
theorem tradeAt_batX_of_soundAt {N p : ℕ} (hN : 2 ≤ N) (hp : 1 ≤ p)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} {C : ℝ} {xs : ℕ → KX.Desc (Fin (qOf N))} {t : ℕ}
    {cs : Circ (SelW KX N p ⊕ Fin t)} (h : SoundAt KX C p M U₀ xs t cs) :
    TradeAt KX (Kup (KX.toScheme selectFor_KX)) p M U₀ xs (tBat N p) (batX N p xs) := by
  obtain ⟨-, hD, -, hall⟩ := h
  exact tradeAt_batX hN hp xs hD hall

end X

end Algo

end Graded
