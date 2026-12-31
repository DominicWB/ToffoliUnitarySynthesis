import GradedSynthesis.Gen.BinSelPoly

/-!
# The binary selection circuit of a list of programs (Proposition 8.2(ii))

Proposition 8.2(ii): for any list of `m ≥ 1` programs (repetitions allowed) on the common
layout and any mode table on `k` control qubits, the selection circuit of Proposition 3.1(ii)
(Eq. (41)) is constructed deterministically in time polynomial in `d` and `m` (and `2^k`), and
the classical computation during its execution takes time polynomial in `d` and `m` (and `2^k`)
on every measurement record.

* `cμL`, `modeListR_cost_ZbX`, `poly_cμL`: the cost of the counted reader of the mode table list
  (`modeListR`) at the bit length `ZbX`; **`genB_list_poly`**: the bounds of `genB_poly` with this
  reader, at most `C (N + p + 2^k + m)^K`;
* `pB`, `kOf_pB`: the precision parameter `2^{l+1} − 3` of the label width `l + 1 ≥ 2`
  (`kOf (pB l) = l`), through which the compiler's bounds of the root call apply;
* `labB`: the label width of a list of `m` programs, minus one: `labB m + 1 = ⌈log₂ m⌉` for
  `m ≥ 3`; a list of one or two programs gets two label wires (the bounds of the compiler's root
  call are available for label widths of at least two), its padded labels selecting the identity;
* `genBinL`, `wcBL`: the generator for the list `xs` and the mode table `μ` (read from the list
  `modeList μ`), and the charge of its controller per ordinary emission excluding feed corrections;
* **`genBinL_spec`**: there are absolute constants `C`, `K` such that for every dimension parameter
  `N ≥ 2` (data qubits `q = qOf N`), every `k`, every list `xs` of `m ≥ 1` programs of the
  implemented layout and every mode table `μ`: every program has a label; the description
  expands to the binary selection circuit `binCirc (modeTab μ) (selS …)` of the padded list with
  its wires numbered by the injective numbering `numB`; this circuit is elementary and implements
  `Precision.binSel` of the programs' unitaries with the mode table `μ`; the bit cost of the
  generator, the size of the description and the cost of the controller on every record of
  outcomes are at most `C (2^q + m + 2^k + 2)^K`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BinSel

open Exec Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Depth Graded.Upper
  Graded.Round Graded.Algo

/-! ### The mode table read from a list -/

/-- The cost bound of the counted reader of the mode table list at the bit length `ZbX`. -/
noncomputable def cμL (N p k m : ℕ) : ℕ := 4 * cB (ZbX N p k m) + m * 2 ^ k * 2

/-- The counted reader of the mode table list costs at most `cμL` per entry. -/
lemma modeListR_cost_ZbX (N p k m : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2)) :
    ∀ v b j, v < m → b < 2 ^ k → j < 2 →
      (modeListR (2 ^ k) (modeList μ) v b j).cost ≤ cμL N p k m := by
  intro v b j hv hb hj
  refine modeListR_cost_le μ hv hb hj ?_
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hZ : 1 ≤ 2 ^ GX.ZF N p := Nat.one_le_two_pow
  have e : 2 ^ ZbX N p k m = 2 ^ GX.ZF N p * 2 ^ k * 2 ^ m * 16 := by
    unfold ZbX; rw [pow_add, pow_add, pow_add]; norm_num
  rw [e]
  have h1 : m * 2 ^ k * 2 < 2 ^ m * 2 ^ k * 2 :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hm (by omega)) (by norm_num)
  have h2 : 2 ^ m * 2 ^ k * 2 ≤ 2 ^ GX.ZF N p * 2 ^ k * 2 ^ m * 16 := by
    calc 2 ^ m * 2 ^ k * 2 = 1 * 2 ^ k * 2 ^ m * 2 := by ring
      _ ≤ 2 ^ GX.ZF N p * 2 ^ k * 2 ^ m * 16 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZ)) (by norm_num)
  omega

/-- The cost bound of the reader is polynomial. -/
lemma poly_cμL : PolyB fun N p k m _ => cμL N p k m := by
  have h1 := PolyB.cB poly_ZbX
  unfold cμL
  binsel_poly

/-- The cost bound of the generator with the reader of the mode table list is polynomial. -/
lemma ECBL_poly : PolyB fun N p k m _ => ECB N p k m (cμL N p k m) (X.QAiX N p) (X.QniX N p)
    (X.QSiX N p) (X.crX N p) := by
  have h1 := PolyB.ofNP (ERB_poly X.poly_QAiX X.poly_QniX X.poly_QSiX X.poly_crX)
  have h2 := poly_ZbX
  have h3 := PolyB.cB poly_ZbX
  have h4 := PolyB.ofNP GX.poly_e
  have h5 := poly_cμL
  refine PolyB.mono ?_ fun N p k m _ _ _ => ECB_le N p k m (cμL N p k m) _ _ _ _
  binsel_poly

/-- **The generator of the binary selection with the mode table read from a list is
polynomial**: with the implemented rank families and the readers of the public data, at the
label width `kOf p + 1`, the bit cost of the generator, the size of the description and the cost
of the controller on every record of outcomes are at most `C (N + p + 2^k + m)^K`. -/
theorem genB_list_poly : ∃ C K : ℕ, ∀ (N p k m : ℕ) (o : Algo.Out N)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)), 2 ≤ N → 1 ≤ p →
    (genB (GX.RX N) (X.rkIX N) (GX.plIX N) N (kOf p) k m (modeListR (2 ^ k) (modeList μ))
        o).cost ≤ C * (N + p + 2 ^ k + m) ^ K ∧
      Prg.size LRule.sem (genB (GX.RX N) (X.rkIX N) (GX.plIX N) N (kOf p) k m
        (modeListR (2 ^ k) (modeList μ)) o).val ≤ C * (N + p + 2 ^ k + m) ^ K ∧
      ∀ ω : List Bool, (Prg.exec LRule.sem (wcB N p k m) (genB (GX.RX N) (X.rkIX N) (GX.plIX N)
        N (kOf p) k m (modeListR (2 ^ k) (modeList μ)) o).val ω).cost ≤
        C * (N + p + 2 ^ k + m) ^ K := by
  obtain ⟨C₁, K₁, h₁⟩ := ECBL_poly
  obtain ⟨C₂, K₂, h₂⟩ := ESB_poly X.poly_QSiX
  obtain ⟨C₃, K₃, h₃⟩ := EWB_poly X.poly_QSiX poly_wcB
  refine ⟨C₁ + C₂ + C₃, K₁ + K₂ + K₃, fun N p k m o μ hN hp => ?_⟩
  have H := X.invHyp_X N p hN hp
  have e1 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := 0) hN
    (show K₁ ≤ K₁ + K₂ + K₃ by omega)
  have e2 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := 0) hN
    (show K₂ ≤ K₁ + K₂ + K₃ by omega)
  have e3 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := 0) hN
    (show K₃ ≤ K₁ + K₂ + K₃ by omega)
  simp only [Nat.add_zero] at e1 e2 e3
  have f1 := Nat.mul_le_mul_left C₁ e1
  have f2 := Nat.mul_le_mul_left C₂ e2
  have f3 := Nat.mul_le_mul_left C₃ e3
  have g : (C₁ + C₂ + C₃) * (N + p + 2 ^ k + m) ^ (K₁ + K₂ + K₃) =
      C₁ * (N + p + 2 ^ k + m) ^ (K₁ + K₂ + K₃) + C₂ * (N + p + 2 ^ k + m) ^ (K₁ + K₂ + K₃) +
        C₃ * (N + p + 2 ^ k + m) ^ (K₁ + K₂ + K₃) := by ring
  have b1 := h₁ N p k m 0 hN hp
  have b2 := h₂ N p k m 0 hN hp
  have b3 := h₃ N p k m 0 hN hp
  simp only [Nat.add_zero] at b1 b2 b3
  refine ⟨?_, ?_, fun ω => ?_⟩
  · have a := (genB_cost_le N p k m o _ (modeListR_cost_ZbX N p k m μ) H).trans b1
    omega
  · have a := (genB_size_le N p k m o (modeListR (2 ^ k) (modeList μ)) H).trans b2
    omega
  · have a := (genB_exec_cost_le (wcB N p k m) N p k m o (modeListR (2 ^ k) (modeList μ)) H
      ω).trans b3
    omega

/-! ### The label width of a list -/

/-- **The precision parameter of the label width `l + 1`**: `2^{l+1} − 3`. -/
def pB (l : ℕ) : ℕ := 2 ^ (l + 1) - 3

/-- `4 ≤ 2^{l+1}` for `l ≥ 1`. -/
lemma four_le_two_pow {l : ℕ} (hl : 1 ≤ l) : 4 ≤ 2 ^ (l + 1) := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- For `l ≥ 1` the label width of the precision parameter `pB l` is `l + 1`. -/
lemma kOf_pB {l : ℕ} (hl : 1 ≤ l) : kOf (pB l) = l := by
  have h4 := four_le_two_pow hl
  have e : pB l + 3 = 2 ^ (l + 1) := by unfold pB; omega
  have := kOf_succ (pB l)
  rw [e, Nat.clog_pow 2 (l + 1) (by norm_num)] at this
  omega

/-- The precision parameter `pB l` is positive for `l ≥ 1`. -/
lemma one_le_pB {l : ℕ} (hl : 1 ≤ l) : 1 ≤ pB l := by
  have := four_le_two_pow hl
  unfold pB
  omega

/-- **The label width of the generator for a list of `m` programs**, minus one: `⌈log₂ m⌉ − 1`
for `m ≥ 3`, and `1` (two label wires) for `m ≤ 2`. -/
def labB (m : ℕ) : ℕ := max 1 (labL m)

/-- The label width of a list is at least two. -/
lemma one_le_labB (m : ℕ) : 1 ≤ labB m := le_max_left _ _

/-- For `m ≥ 3` programs the label width is `⌈log₂ m⌉`. -/
lemma labB_succ {m : ℕ} (hm : 3 ≤ m) : labB m + 1 = Nat.clog 2 m := by
  have h1 := labL_succ (show 2 ≤ m by omega)
  have h2 : 2 ≤ Nat.clog 2 m := by
    have : 2 ^ 1 < m := by omega
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 this
  unfold labB
  omega

/-- Every program of the list has a label. -/
lemma le_two_pow_labB (m : ℕ) : m ≤ 2 ^ (labB m + 1) :=
  (le_two_pow_labL m).trans (Nat.pow_le_pow_right (by norm_num) (by unfold labB; omega))

/-- The number of labels is at most `2m + 4`. -/
lemma two_pow_labB_le (m : ℕ) : 2 ^ (labB m + 1) ≤ 2 * m + 4 := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have e : labB m = 1 := by
      have : Nat.clog 2 m ≤ 2 := by
        rw [Nat.clog_le_iff_le_pow (by norm_num)]
        omega
      unfold labB labL
      omega
    rw [e]
    omega
  · rw [labB_succ hm]
    have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := m) (by omega)
    rw [Nat.pred_eq_sub_one] at h
    have hc : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

/-- The data wires bound the dimension parameter: `N ≤ 2^{qOf N}`. -/
lemma le_two_pow_qOf (N : ℕ) : N ≤ 2 ^ qOf N :=
  (Nat.le_pow_clog (by norm_num) N).trans
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-! ### Proposition 8.2(ii) -/

/-- **The generator of the binary selection circuit of a list of `m` programs** of the
implemented layout at the dimension parameter `N`, on `k` control qubits with the mode table `μ`
(read from the list `modeList μ`): the label width `labB m + 1`, the readers of the public data
and the implemented rank families. -/
noncomputable def genBinL (N k m : ℕ) (μ : Fin m → Bits (Fin k) → Bits (Fin 2))
    (xs : Algo.Out N) : Cnt (Prg LRule ℕ) :=
  genBin (GX.RX N) (X.rkIX N) (GX.plIX N) N (labB m) k m (modeListR (2 ^ k) (modeList μ)) xs

/-- Ordinary emission rate for binary selection of a list of `m` programs.
The controller uses four words of `ZbX` bits. A feed computes corrections with the counted rule, then uses `emit 0`. -/
noncomputable def wcBL (N k m : ℕ) : ℕ := wcB N (pB (labB m)) k m

/-- **Proposition 8.2(ii)**: there are absolute constants `C`, `K` such that for every dimension
parameter `N ≥ 2` (with `q = qOf N` data qubits), every number `k` of control qubits, every list
`xs` of `m ≥ 1` programs of the implemented layout (repetitions allowed) and every mode table
`μ`:

* every program has a label (`m ≤ 2^{labB m + 1}`);
* the description generated by `genBinL` expands to the binary selection circuit
  `binCirc (modeTab μ) (selS …)` of the list padded by repetition, with its wires numbered by the
  injective numbering `numB`;
* this circuit is elementary and implements the binary selection `Precision.binSel` of the
  programs' unitaries `KX.unit (xs j)`, `j < m`, with the mode table `μ` (Eq. (41)), on the
  clean embedding of its temporaries;
* the bit cost of the generator, the size of the description and the cost of the controller
  (charge `wcBL` per ordinary emission excluding feed corrections) on every record of outcomes are at most
  `C (2^q + m + 2^k + 2)^K`. -/
theorem genBinL_spec : ∃ C K : ℕ, ∀ (N k m : ℕ) (xs : Algo.Out N)
    (μ : Fin m → Bits (Fin k) → Bits (Fin 2)), 2 ≤ N →
    m ≤ 2 ^ (labB m + 1) ∧
    Prg.circ LRule.sem (genBinL N k m μ xs).val =
      (binCircX (qOf N) (hlN N) (labB m) k m μ
        (fun y => padN m xs (Precision.bitsVal y))).map numB ∧
    (binCircX (qOf N) (hlN N) (labB m) k m μ (fun y => padN m xs (Precision.bitsVal y))).Elem ∧
    Implements (binCircX (qOf N) (hlN N) (labB m) k m μ
        (fun y => padN m xs (Precision.bitsVal y)))
      (cleanEmb (Fin k ⊕ (Fin (labB m + 1) ⊕ (Fin (qOf N) ⊕ Fin (concWork (X.lN N)))))
        (Fin 2 ⊕ (Precision.Bin.LkT (Precision.Bin.rL (labB m + 1))
          (Precision.Bin.cL (labB m + 1)) k ⊕
          Fin (Fintype.card (TWRt (X.lN N) (labB m + 1))))))
      (Precision.binSel (fun j : Fin m => Level.KX.unit (xs j)) μ) ∧
    (genBinL N k m μ xs).cost ≤ C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K ∧
    Prg.size LRule.sem (genBinL N k m μ xs).val ≤ C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K ∧
    ∀ ω : List Bool, (Prg.exec LRule.sem (wcBL N k m) (genBinL N k m μ xs).val ω).cost ≤
      C * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by
  obtain ⟨C, K, hCK⟩ := genB_list_poly
  refine ⟨C * 3 ^ K, K, fun N k m xs μ hN => ?_⟩
  have hl := one_le_labB m
  have H := X.invHyp_X N (pB (labB m)) hN (one_le_pB hl)
  obtain ⟨hc, hs, he⟩ := hCK N (pB (labB m)) k m (binIn m xs) μ hN (one_le_pB hl)
  rw [kOf_pB hl] at hc hs he
  -- the base
  have hX : N + pB (labB m) + 2 ^ k + m ≤ 3 * (2 ^ qOf N + m + 2 ^ k + 2) := by
    have h1 := le_two_pow_qOf N
    have h2 := two_pow_labB_le m
    have h3 : pB (labB m) ≤ 2 ^ (labB m + 1) := Nat.sub_le _ _
    have h4 : 1 ≤ 2 ^ qOf N := Nat.one_le_two_pow
    have h5 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hXK : C * (N + pB (labB m) + 2 ^ k + m) ^ K ≤
      C * 3 ^ K * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by
    calc C * (N + pB (labB m) + 2 ^ k + m) ^ K
        ≤ C * (3 * (2 ^ qOf N + m + 2 ^ k + 2)) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX K)
      _ = C * 3 ^ K * (2 ^ qOf N + m + 2 ^ k + 2) ^ K := by rw [mul_pow]; ring
  refine ⟨le_two_pow_labB m,
    genBin_val N (labB m) k m xs μ _ (fun v hv b j => modeListR_val μ v hv b j) (GX.RX_OK N)
      H.ok (GX.plIX_OK N), (binCircX_spec N (labB m) k m μ xs).1,
    (binCircX_spec N (labB m) k m μ xs).2, hc.trans hXK, hs.trans hXK, fun ω => ?_⟩
  exact (he ω).trans hXK

end BinSel

end Gen

end Graded
