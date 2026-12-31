import GradedSynthesis.Gen.BinSelCost
import GradedSynthesis.Algo.ImplementedX

/-!
# The generator of the binary selection is polynomial (Proposition 8.2(ii))

The generator `genB` of the description of the binary selection circuit (`Gen/BinSelGen.lean`)
at the label width `L = kOf p + 1` uses the compiler's annotation, family and description of the
root call (`GX.annLX`, `GX.famX`, `GX.callGX`). With the readers `GX.RX N`, `GX.plIX N` of the
public data and rank families `rkI` satisfying the hypotheses `GX.InvHyp` of the compiler:

* `ZbX N p k m = ZF + k + m + 4`: the bit length of the lookups (`k` control qubits, `m`
  labels); `wcB = 4 (ZbX + 1)`: the charge of the controller per ordinary emission excluding feed corrections;
* `ECB`, `ESB`, `EWB`: the explicit bounds; **`genB_cost_le`**, **`genB_size_le`**,
  **`genB_work_le`**, **`genB_exec_cost_le`**: the cost of the generator, the size of the
  description and the cost of the controller on every record of outcomes;
* `PolyB`: a polynomial bound in `N + p + 2^k + m + c` (for `N ≥ 2`, `p ≥ 1`), closed under sums,
  products, powers and smaller functions, containing the polynomial functions of `N` and `p`
  (`PolyB.ofNP`), `2^k`, `k`, `m`, `c` and the costs `cB Z` of `Z`-bit operations;
* **`genB_poly`**: for the implemented rank families `Algo.X.rkIX`, the cost of the generator,
  the size of the description and the cost of the controller on every record are at most
  `C (N + p + 2^k + m + c_μ)^K` for absolute constants `C`, `K`, where `c_μ` bounds the cost of
  the counted mode table.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BinSel

open Exec Graded.Level Graded.Level.Pub Graded.Depth Graded.Upper Graded.Round Graded.Algo

/-! ### The bit length of the lookups -/

/-- **The bit length of the lookups**: `ZF + k + m + 4` for `k` control qubits and `m` labels. -/
noncomputable def ZbX (N p k m : ℕ) : ℕ := GX.ZF N p + k + m + 4

/-- Each ordinary emission costs four words of `ZbX` bits. The counted rule computes
feed corrections and `emit 0` dispatches them at zero additional charge. -/
noncomputable def wcB (N p k m : ℕ) : ℕ := 4 * (ZbX N p k m + 1)

/-- The numbers of the root are below `2^{ZF}`. -/
lemma sz_SelX_lt (N p : ℕ) : (GX.SelX N p).rt.sz < 2 ^ GX.ZF N p :=
  GX.lt_ZF_of_ZX (Crude.selN_sz_lt_ZX N p)

/-- The number of the selector's wires is below `2^{ZF}`. -/
lemma nSB_SelX_lt (N p : ℕ) : nSB (GX.SelX N p) < 2 ^ GX.ZF N p := by
  have h := GX.lt_ZF_of_ZX (Crude.selN_sum_lt_ZX N p)
  have e : nSB (GX.SelX N p) = 2 + ((kOf p + 1) + (qOf N + concWork (Algo.X.lN N))) +
      Fintype.card (RtSel.TWRt (Algo.X.lN N) (kOf p + 1)) := rfl
  omega

/-- The operands of the lookups are below `2^{ZbX}`. -/
lemma ZbX_conds (N p k m : ℕ) :
    (kOf p + 1) + k + 2 ≤ ZbX N p k m ∧
    nSB (GX.SelX N p) + k + Rk.card (Precision.Bin.LkT (Precision.Bin.rL (kOf p + 1))
      (Precision.Bin.cL (kOf p + 1)) k) <
      2 ^ ZbX N p k m ∧
    m < 2 ^ ZbX N p k m := by
  have hlin := GX.lin_le_ZF N p
  have hS := nSB_SelX_lt N p
  have hcard := card_LkT (Lr := Precision.Bin.rL (kOf p + 1))
    (Lc := Precision.Bin.cL (kOf p + 1)) (k := k)
  have hL : kOf p + 1 ≤ GX.ZF N p := by omega
  have hpL : 2 ^ (kOf p + 1) ≤ 2 ^ GX.ZF N p := Nat.pow_le_pow_right (by norm_num) hL
  have hr : 2 ^ Precision.Bin.rL (kOf p + 1) ≤ 2 ^ GX.ZF N p :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Precision.Bin.rL_le _)) hpL
  have hc : 2 ^ Precision.Bin.cL (kOf p + 1) ≤ 2 ^ GX.ZF N p :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by simp only [Precision.Bin.cL]; omega)) hpL
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hm : m < 2 ^ m := Nat.lt_two_pow_self
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hZ1 : 1 ≤ 2 ^ GX.ZF N p := Nat.one_le_two_pow
  have e : 2 ^ ZbX N p k m = 2 ^ GX.ZF N p * 2 ^ k * 2 ^ m * 16 := by
    unfold ZbX; rw [pow_add, pow_add, pow_add]; norm_num
  refine ⟨by unfold ZbX; omega, ?_, ?_⟩
  · rw [e, hcard]
    set A := 2 ^ GX.ZF N p
    set K := 2 ^ k
    set M := 2 ^ m
    have h1 : 2 ^ Precision.Bin.rL (kOf p + 1) * K ≤ A * K := Nat.mul_le_mul_right _ hr
    have h2 : A ≤ A * K := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : K ≤ A * K := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : A * K ≤ A * K * M := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have h5 : 2 ^ m ≤ 2 ^ ZbX N p k m := Nat.pow_le_pow_right (by norm_num) (by unfold ZbX; omega)
    omega

/-! ### The bounds at the public data -/

/-- **The cost bound of the generator of the binary selection** at the public data: the
annotation of the `2^{kOf p + 1}` programs, the arithmetic and the two lookups, the root and the
root call (`AcX`, `ncX`), the legalisation. -/
noncomputable def ECB (N p k m cμ QAi Qni QSi cr : ℕ) : ℕ :=
  (GX.Bann N p + (kOf p + 1) * cB (kOf p + 2) + 2 ^ (kOf p + 1) * (GX.Bann N p + 1)) +
  (7 * cB (ZbX N p k m) + 2 ^ 12 * (2 ^ (kOf p + 1) * 2 ^ k) *
      ((ZbX N p k m + 1) * (cB (ZbX N p k m) + (cB (ZbX N p k m) + cμ) + 1)) +
    (((GX.SelX N p).rt.Lr + (GX.SelX N p).rt.Lc + 27) * cB (GX.ZF N p) +
      (GX.AcX N p QAi Qni cr + GX.ncX N p Qni * (13 * cB (GX.ZF N p))) +
      Root.rtCost (GX.SelX N p).rt (GX.ZF N p) (7 * cB (GX.ZF N p)) (GX.cfX N p)) +
    ((GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt) * (3 * cB (GX.ZF N p) + 8) +
      (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4)) + 3)

/-- **The size bound of the description of the binary selection** at the public data. -/
noncomputable def ESB (N p k QSi : ℕ) : ℕ :=
  2 * (30 * (2 ^ (kOf p + 1) * 2 ^ k) + 1) +
    3 * (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4) + 3

/-- **The bound of the work of the controller** on the description of the binary selection. -/
noncomputable def EWB (wc N p k QSi : ℕ) : ℕ :=
  2 * (wc * (30 * (2 ^ (kOf p + 1) * 2 ^ k)) + 1) +
    (3 + Root.lExtra (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4)) *
      (GX.SzX N p QSi * (3 * wc + CRule.cbound (GX.SzX N p QSi) + 1) +
        wc * Root.rtLen (GX.SelX N p).rt + 4) + 2

section Public

variable {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk}

/-- **The cost of the generator of the binary selection at the public data**, for the label
width `kOf p + 1`, `k` control qubits, `m` labels and a counted mode table of cost at most
`c_μ`. -/
theorem genB_cost_le (N p k m : ℕ) (o : Algo.Out N) (μR : ℕ → ℕ → ℕ → Cnt Bool) {cμ : ℕ}
    (hμ : ∀ v b j, v < m → b < 2 ^ k → j < 2 → (μR v b j).cost ≤ cμ)
    {cR cr QAi Qni QSi : ℕ} (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).cost ≤
      ECB N p k m cμ QAi Qni QSi cr := by
  obtain ⟨hC, hS, hSh⟩ := GX.callGX_bounds N p o H
  obtain ⟨hZb, hZb', hm⟩ := ZbX_conds N p k m
  have hann := GX.annLX_cost_le (GX.RX N) N p o (B := GX.Bann N p)
    (fun j => GX.annX_cost_le N p o j)
  have he := binR_cost_le (qOf N) (Algo.hlN N) (kOf p) (Z := GX.ZF N p) (Zb := ZbX N p k m)
    (cf := GX.cfX N p) (cμ := cμ) k m μR
    (fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o).val)
    (callGB (GX.RX N) rkI (GX.plIX N) N (kOf p) (famB (kOf p) (GX.annLX (GX.RX N) N p o).val))
    (sz_SelX_lt N p) (nSB_SelX_lt N p) hZb hZb' hm
    (fun a b i j ha hb hi hj => GX.rootFR_cost_le_cfX N p o a b i j ha hb hi hj) hμ hC hS hSh
  have e : (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).cost =
      (annLB (GX.RX N) N (kOf p) o).cost +
        (emitB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR
          (annLB (GX.RX N) N (kOf p) o).val).cost :=
    cost_bind _ _
  rw [e]
  unfold ECB
  exact Nat.add_le_add hann he

/-- **The size of the description of the binary selection at the public data.** -/
theorem genB_size_le (N p k m : ℕ) (o : Algo.Out N) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    {cR cr QAi Qni QSi : ℕ} (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.size LRule.sem (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).val ≤
      ESB N p k QSi := by
  obtain ⟨-, hS, -⟩ := GX.callGX_bounds N p o H
  have h := binR_size_le (qOf N) (Algo.hlN N) (kOf p) (Z := GX.ZF N p) k m μR
    (fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o).val)
    (callGB (GX.RX N) rkI (GX.plIX N) N (kOf p) (famB (kOf p) (GX.annLX (GX.RX N) N p o).val))
    (nSB_SelX_lt N p) hS
  rw [show (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).val =
    (emitB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR
      (annLB (GX.RX N) N (kOf p) o).val).val from val_bind _ _]
  exact h

/-- **The work of the controller on the description of the binary selection at the public
data.** -/
theorem genB_work_le (wc N p k m : ℕ) (o : Algo.Out N) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    {cR cr QAi Qni QSi : ℕ} (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) :
    Prg.work LRule.sem wc (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).val ≤
      EWB wc N p k QSi := by
  obtain ⟨-, hS, hSh⟩ := GX.callGX_bounds N p o H
  have h := binR_work_le (qOf N) (Algo.hlN N) (kOf p) wc (Z := GX.ZF N p) k m μR
    (fmB (GX.RX N) (kOf p) (GX.annLX (GX.RX N) N p o).val)
    (callGB (GX.RX N) rkI (GX.plIX N) N (kOf p) (famB (kOf p) (GX.annLX (GX.RX N) N p o).val))
    (nSB_SelX_lt N p) hS hSh
  rw [show (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).val =
    (emitB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR
      (annLB (GX.RX N) N (kOf p) o).val).val from val_bind _ _]
  exact h

/-- **The cost of the controller on every record of outcomes** is at most the work bound. -/
theorem genB_exec_cost_le (wc N p k m : ℕ) (o : Algo.Out N) (μR : ℕ → ℕ → ℕ → Cnt Bool)
    {cR cr QAi Qni QSi : ℕ} (H : GX.InvHyp N p rkI cR cr QAi Qni QSi) (ω : List Bool) :
    (Prg.exec LRule.sem wc (genB (GX.RX N) rkI (GX.plIX N) N (kOf p) k m μR o).val ω).cost ≤
      EWB wc N p k QSi :=
  (Prg.exec_cost_le LRule.sem wc _ ω).trans (genB_work_le wc N p k m o μR H)

end Public

/-! ### Polynomial bounds in `N + p + 2^k + m + c` -/

/-- **A polynomial bound in `N + p + 2^k + m + c`** for `N ≥ 2` and `p ≥ 1`. -/
def PolyB (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ C K : ℕ, ∀ N p k m c, 2 ≤ N → 1 ≤ p → f N p k m c ≤ C * (N + p + 2 ^ k + m + c) ^ K

namespace PolyB

/-- Powers of the base are monotone. -/
lemma pow_mono_base {N p k m c : ℕ} (hN : 2 ≤ N) {a b : ℕ} (h : a ≤ b) :
    (N + p + 2 ^ k + m + c) ^ a ≤ (N + p + 2 ^ k + m + c) ^ b :=
  Nat.pow_le_pow_right (by have := Nat.one_le_two_pow (n := k); omega) h

/-- Constants are polynomial. -/
lemma const (C : ℕ) : PolyB fun _ _ _ _ _ => C := ⟨C, 0, fun _ _ _ _ _ _ _ => by simp⟩

/-- Functions below a polynomial bound are polynomial. -/
lemma mono {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hg : PolyB g)
    (h : ∀ N p k m c, 2 ≤ N → 1 ≤ p → f N p k m c ≤ g N p k m c) : PolyB f := by
  obtain ⟨C, K, hC⟩ := hg
  exact ⟨C, K, fun N p k m c hN hp => (h N p k m c hN hp).trans (hC N p k m c hN hp)⟩

/-- Sums of polynomial functions are polynomial. -/
lemma add {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) :
    PolyB fun N p k m c => f N p k m c + g N p k m c := by
  obtain ⟨C₁, K₁, h₁⟩ := hf
  obtain ⟨C₂, K₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, K₁ + K₂, fun N p k m c hN hp => ?_⟩
  have e1 := pow_mono_base (p := p) (k := k) (m := m) (c := c) hN (show K₁ ≤ K₁ + K₂ by omega)
  have e2 := pow_mono_base (p := p) (k := k) (m := m) (c := c) hN (show K₂ ≤ K₁ + K₂ by omega)
  calc f N p k m c + g N p k m c ≤ C₁ * (N + p + 2 ^ k + m + c) ^ K₁ +
        C₂ * (N + p + 2 ^ k + m + c) ^ K₂ :=
        Nat.add_le_add (h₁ N p k m c hN hp) (h₂ N p k m c hN hp)
    _ ≤ C₁ * (N + p + 2 ^ k + m + c) ^ (K₁ + K₂) + C₂ * (N + p + 2 ^ k + m + c) ^ (K₁ + K₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (C₁ + C₂) * (N + p + 2 ^ k + m + c) ^ (K₁ + K₂) := by ring

/-- Products of polynomial functions are polynomial. -/
lemma mul {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) :
    PolyB fun N p k m c => f N p k m c * g N p k m c := by
  obtain ⟨C₁, K₁, h₁⟩ := hf
  obtain ⟨C₂, K₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, K₁ + K₂, fun N p k m c hN hp => ?_⟩
  calc f N p k m c * g N p k m c ≤ (C₁ * (N + p + 2 ^ k + m + c) ^ K₁) *
        (C₂ * (N + p + 2 ^ k + m + c) ^ K₂) :=
        Nat.mul_le_mul (h₁ N p k m c hN hp) (h₂ N p k m c hN hp)
    _ = C₁ * C₂ * (N + p + 2 ^ k + m + c) ^ (K₁ + K₂) := by ring

/-- Powers of polynomial functions are polynomial. -/
lemma pow {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PolyB f) (n : ℕ) :
    PolyB fun N p k m c => f N p k m c ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using mul ih hf

/-- A polynomial bound in `N + p` is a polynomial bound in `N + p + 2^k + m + c`. -/
lemma ofNP {f : ℕ → ℕ → ℕ} (hf : PolyNP f) : PolyB fun N p _ _ _ => f N p := by
  obtain ⟨C, K, hC⟩ := hf
  refine ⟨C, K, fun N p k m c hN hp => (hC N p hN hp).trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := k); omega) K

/-- `2^k` is polynomial. -/
lemma pk : PolyB fun _ _ k _ _ => 2 ^ k :=
  ⟨1, 1, fun N p k m c _ _ => by
    show 2 ^ k ≤ 1 * (N + p + 2 ^ k + m + c) ^ 1
    rw [pow_one, one_mul]
    have := Nat.one_le_two_pow (n := k)
    omega⟩

/-- `k` is polynomial. -/
lemma kk : PolyB fun _ _ k _ _ => k :=
  mono pk fun _ _ _ _ _ _ _ => (Nat.lt_two_pow_self).le

/-- `m` is polynomial. -/
lemma mm : PolyB fun _ _ _ m _ => m :=
  ⟨1, 1, fun N p k m c _ _ => by
    show m ≤ 1 * (N + p + 2 ^ k + m + c) ^ 1
    rw [pow_one, one_mul]
    have := Nat.one_le_two_pow (n := k)
    omega⟩

/-- `c` is polynomial. -/
lemma cc : PolyB fun _ _ _ _ c => c :=
  ⟨1, 1, fun N p k m c _ _ => by
    show c ≤ 1 * (N + p + 2 ^ k + m + c) ^ 1
    rw [pow_one, one_mul]
    have := Nat.one_le_two_pow (n := k)
    omega⟩

/-- **The cost of one operation on numbers of `Z` bits** is polynomial when `Z` is. -/
lemma cB {Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hZ : PolyB Z) :
    PolyB fun N p k m c => Exec.cB (Z N p k m c) := by
  have h := mul (const 4) (pow (add (mul (const 2) hZ) (const 1)) 2)
  exact mono h fun _ _ _ _ _ _ _ => le_of_eq rfl

end PolyB

/-- **Decomposition into polynomial quantities** in `N + p + 2^k + m + c`. -/
syntax "binsel_poly" : tactic

macro_rules
  | `(tactic| binsel_poly) => `(tactic| first
    | ((with_reducible apply PolyB.add) <;> binsel_poly)
    | ((with_reducible apply PolyB.mul) <;> binsel_poly)
    | ((with_reducible apply PolyB.pow) <;> binsel_poly)
    | with_reducible exact PolyB.const _
    | with_reducible exact PolyB.pk | with_reducible exact PolyB.kk
    | with_reducible exact PolyB.mm | with_reducible exact PolyB.cc
    | with_reducible assumption)

/-- The bit length of the lookups is polynomial. -/
lemma poly_ZbX : PolyB fun N p k m _ => ZbX N p k m := by
  have := PolyB.ofNP GX.ZF_poly
  unfold ZbX
  binsel_poly

/-- The charge of the controller is polynomial. -/
lemma poly_wcB : PolyB fun N p k m _ => wcB N p k m := by
  have := poly_ZbX
  unfold wcB
  binsel_poly

section Q

variable {QAi Qni QSi cr : ℕ → ℕ → ℕ} (hA : PolyNP QAi) (hn : PolyNP Qni) (hS : PolyNP QSi)
  (hr : PolyNP cr)

/-- The cost of the root generator, the root call and the legalisation (the part of `ECB` in `N`
and `p`). -/
noncomputable def ERB (N p QAi Qni QSi cr : ℕ) : ℕ :=
  (GX.Bann N p + (kOf p + 1) * cB (kOf p + 2) + 2 ^ (kOf p + 1) * (GX.Bann N p + 1)) +
  ((((GX.SelX N p).rt.Lr + (GX.SelX N p).rt.Lc + 27) * cB (GX.ZF N p) +
      (GX.AcX N p QAi Qni cr + GX.ncX N p Qni * (13 * cB (GX.ZF N p))) +
      Root.rtCost (GX.SelX N p).rt (GX.ZF N p) (7 * cB (GX.ZF N p)) (GX.cfX N p)) +
    ((GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt) * (3 * cB (GX.ZF N p) + 8) +
      (GX.SzX N p QSi + Root.rtLen (GX.SelX N p).rt + 4)) + 3)

/-- The cost bound `ECB` is the part `ERB` in `N`, `p` and the lookups. -/
lemma ECB_le (N p k m c QAi Qni QSi cr : ℕ) :
    ECB N p k m c QAi Qni QSi cr ≤ ERB N p QAi Qni QSi cr +
      (7 * cB (ZbX N p k m) + 2 ^ 12 * (2 ^ (kOf p + 1) * 2 ^ k) *
        ((ZbX N p k m + 1) * (cB (ZbX N p k m) + (cB (ZbX N p k m) + c) + 1))) := by
  unfold ECB ERB
  omega

include hA hn hS hr in
/-- The part of the cost bound in `N` and `p` is polynomial. -/
lemma ERB_poly : PolyNP fun N p => ERB N p (QAi N p) (Qni N p) (QSi N p) (cr N p) := by
  have h1 := GX.poly_Bann
  have h2 := GX.poly_AcX hA hn hr
  have h3 := GX.poly_ncX hn
  have h4 := GX.poly_SzX hS
  have h5 := GX.poly_cfX
  have hrt : PolyNP fun N p => Root.rtCost (GX.SelX N p).rt (GX.ZF N p) (7 * cB (GX.ZF N p))
      (GX.cfX N p) := by
    have hb : PolyNP fun N p => 200 * ((2 ^ (GX.SelX N p).rt.Lr + 1) *
        (2 ^ (GX.SelX N p).rt.Lc + 1) * ((GX.SelX N p).rt.w + 1) ^ 2) *
        ((GX.ZF N p + 1) * (cB (GX.ZF N p) + 7 * cB (GX.ZF N p) + GX.cfX N p + 1)) := by
      poly
    refine PolyNP.mono hb fun N p _ _ => ?_
    obtain ⟨hLr, hLc, -⟩ := Root.lt_of_sz (GX.SelX N p).rt (sz_SelX_lt N p)
    exact Root.rtCost_le (GX.SelX N p).rt hLr hLc
  have hLr : PolyNP fun N p => (GX.SelX N p).rt.Lr :=
    PolyNP.mono GX.poly_rtLr fun _ _ _ _ => (Nat.lt_two_pow_self).le
  have hLc : PolyNP fun N p => (GX.SelX N p).rt.Lc :=
    PolyNP.mono GX.poly_rtLc fun _ _ _ _ => (Nat.lt_two_pow_self).le
  unfold ERB
  poly

include hA hn hS hr in
/-- **The cost bound of the generator of the binary selection is polynomial.** -/
theorem ECB_poly :
    PolyB fun N p k m c => ECB N p k m c (QAi N p) (Qni N p) (QSi N p) (cr N p) := by
  have h1 := PolyB.ofNP (ERB_poly hA hn hS hr)
  have h2 := poly_ZbX
  have h3 := PolyB.cB poly_ZbX
  have h4 := PolyB.ofNP GX.poly_e
  refine PolyB.mono ?_ fun N p k m c _ _ => ECB_le N p k m c _ _ _ _
  binsel_poly

include hS in
/-- **The size bound of the description of the binary selection is polynomial.** -/
theorem ESB_poly : PolyB fun N p k _ _ => ESB N p k (QSi N p) := by
  have h1 := PolyB.ofNP (GX.poly_SzX hS)
  have h2 := PolyB.ofNP GX.poly_rtLen
  have h4 := PolyB.ofNP GX.poly_e
  unfold ESB
  binsel_poly

include hS in
/-- **The work bound of the controller on the description of the binary selection is
polynomial**, for a polynomial charge `wc` per ordinary emission excluding feed corrections. -/
theorem EWB_poly {wc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hw : PolyB wc) :
    PolyB fun N p k m c => EWB (wc N p k m c) N p k (QSi N p) := by
  have hSz := GX.poly_SzX hS
  have hL : PolyNP fun N p =>
      Root.lExtra (GX.SzX N p (QSi N p) + Root.rtLen (GX.SelX N p).rt + 4) := by
    unfold Root.lExtra
    have h1 : PolyNP fun N p => GX.SzX N p (QSi N p) + Root.rtLen (GX.SelX N p).rt + 4 := by poly
    have h2 := PolyNP.cB h1
    poly
  have hc : PolyNP fun N p => CRule.cbound (GX.SzX N p (QSi N p)) :=
    PolyNP.mono (PolyNP.smul (2 ^ 16) (PolyNP.pow (PolyNP.add hSz (PolyNP.const 1)) 7))
      fun N p _ _ => PrgLeaf.cbound_le_pow _
  have h1 := PolyB.ofNP hSz
  have h2 := PolyB.ofNP hL
  have h3 := PolyB.ofNP hc
  have h4 := PolyB.ofNP GX.poly_rtLen
  have h5 := PolyB.ofNP GX.poly_e
  unfold EWB
  binsel_poly

end Q

/-- **The generator of the binary selection is polynomial** (Proposition 8.2(ii)): with the
implemented rank families `Algo.X.rkIX` and the readers of the public data, for the label width
`kOf p + 1`, `k` control qubits, `m` labels and a counted mode table of cost at most `c_μ` per
entry, the bit cost of the generator, the size of the description and the cost of the
controller (charge `wcB` per ordinary emission excluding feed corrections) on every record of outcomes are at most
`C (N + p + 2^k + m + c_μ)^K`, for absolute constants `C` and `K`. -/
theorem genB_poly : ∃ C K : ℕ, ∀ (N p k m : ℕ) (o : Algo.Out N)
    (μR : ℕ → ℕ → ℕ → Cnt Bool) (cμ : ℕ), 2 ≤ N → 1 ≤ p →
    (∀ v b j, v < m → b < 2 ^ k → j < 2 → (μR v b j).cost ≤ cμ) →
    (genB (GX.RX N) (Algo.X.rkIX N) (GX.plIX N) N (kOf p) k m μR o).cost ≤
        C * (N + p + 2 ^ k + m + cμ) ^ K ∧
      Prg.size LRule.sem (genB (GX.RX N) (Algo.X.rkIX N) (GX.plIX N) N (kOf p) k m μR o).val ≤
        C * (N + p + 2 ^ k + m + cμ) ^ K ∧
      ∀ ω : List Bool, (Prg.exec LRule.sem (wcB N p k m)
        (genB (GX.RX N) (Algo.X.rkIX N) (GX.plIX N) N (kOf p) k m μR o).val ω).cost ≤
        C * (N + p + 2 ^ k + m + cμ) ^ K := by
  obtain ⟨C₁, K₁, h₁⟩ := ECB_poly Algo.X.poly_QAiX Algo.X.poly_QniX Algo.X.poly_QSiX
    Algo.X.poly_crX
  obtain ⟨C₂, K₂, h₂⟩ := ESB_poly Algo.X.poly_QSiX
  obtain ⟨C₃, K₃, h₃⟩ := EWB_poly Algo.X.poly_QSiX poly_wcB
  refine ⟨C₁ + C₂ + C₃, K₁ + K₂ + K₃, fun N p k m o μR cμ hN hp hμ => ?_⟩
  have H := Algo.X.invHyp_X N p hN hp
  have e1 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := cμ) hN
    (show K₁ ≤ K₁ + K₂ + K₃ by omega)
  have e2 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := cμ) hN
    (show K₂ ≤ K₁ + K₂ + K₃ by omega)
  have e3 := PolyB.pow_mono_base (p := p) (k := k) (m := m) (c := cμ) hN
    (show K₃ ≤ K₁ + K₂ + K₃ by omega)
  have f1 := Nat.mul_le_mul_left C₁ e1
  have f2 := Nat.mul_le_mul_left C₂ e2
  have f3 := Nat.mul_le_mul_left C₃ e3
  have g : (C₁ + C₂ + C₃) * (N + p + 2 ^ k + m + cμ) ^ (K₁ + K₂ + K₃) =
      C₁ * (N + p + 2 ^ k + m + cμ) ^ (K₁ + K₂ + K₃) +
        C₂ * (N + p + 2 ^ k + m + cμ) ^ (K₁ + K₂ + K₃) +
        C₃ * (N + p + 2 ^ k + m + cμ) ^ (K₁ + K₂ + K₃) := by ring
  refine ⟨?_, ?_, fun ω => ?_⟩
  · have a := (genB_cost_le N p k m o μR hμ H).trans (h₁ N p k m cμ hN hp)
    omega
  · have a := (genB_size_le N p k m o μR H).trans (h₂ N p k m cμ hN hp)
    omega
  · have a := (genB_exec_cost_le (wcB N p k m) N p k m o μR H ω).trans (h₃ N p k m cμ hN hp)
    omega

end BinSel

end Gen

end Graded
