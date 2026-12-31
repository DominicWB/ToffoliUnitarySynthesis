import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Colour.Blk
import GradedSynthesis.Round.Seeds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Elementary recursive level contract

Defines the `RecordsAre.map_of`-ready, retained-indicator-aware, directly-`Circ.Elem` recursive
level contract `ElemLevel` parameterized by an arbitrary coherent seed family
`CSF : CoherentSeedFam` and an arbitrary routed-bank schedule `SB : ScheduleBanks`:

* `PW l H`: persistent wire type `WW4 ⊕ DW` of `Round.decU hl H`.
* `tauRec SB hl H`: exact record-weight count recurrence (`tauRec 1 = 6 * s_k * wLeaf`,
  `tauRec (H + 1) = 3 * s_j * (wLevH (H + 1) + tauRec H)`).
* `LevelCost` and `LevelBounds`: six-counter linear resource bounds in
  `(1, 2^Lr * 2^Lin, 2^Lc, (2^Lr * 2^Lc) / log₂(2 + 2^Lc) * 2^Lin)`.
* `FrameC`: circuit-level wire frame predicate with composition helpers.
* `GoodG`, `LevDom`, `LevWires`: injective level wire placement supporting arbitrary ambient
  wire types `ι`, arbitrary spectators, and retained combined one-hot indicators `gIn`.
* `pendAll_reindex`: pending-state array reindexing across arbitrary slot bijections.
* `ElemLevel`: polymorphic directly-`Circ.Elem` level builder with `scrN` depending only on
  `(Lr, Lc, Lin)` and exact `RecordsAre` match to `Round.decU hl H` on arbitrary supported `E`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Prop21

/-! ### Persistent wire type and exact record-weight recurrence -/

/-- Full persistent wire type of `Round.decU hl H` at layout `l` and height `H`. -/
abbrev PW (l H : ℕ) : Type :=
  Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H ⊕
    Prog.DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) H

/-- Exact measurement-weight exponent `tauRec SB hl H` for `teleWeights` at height `H`:
* `H = 0`: `0`,
* `H = 1`: `6 * s_k * wLeaf hl` (`3 * s_k` leaf calls, each consuming two width-`wLeaf` states),
* `H + 2`: `3 * s_j * (wLevH (H + 2) + tauRec (H + 1))` for `H + 1 < kk l + 1`. -/
noncomputable def tauRec (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) : ℕ → ℕ
  | 0 => 0
  | 1 => 6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * wLeaf hl
  | H + 2 =>
    if _ : H + 1 < Depth.kk l + 1 then
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - (H + 1))) *
        (wLevH SB.bank hl (H + 2) + tauRec SB hl (H + 1))
    else 0

@[simp] lemma tauRec_zero (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    tauRec SB hl 0 = 0 := rfl

lemma tauRec_one (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    tauRec SB hl 1 = 6 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) * wLeaf hl := rfl

lemma tauRec_one_eq_hcL (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    tauRec SB hl 1 = 3 * 2 ^ Round.hcL l 0 * (wLeaf hl + wLeaf hl) := by
  rw [tauRec_one]
  simp only [Round.hcL, Round.cbS, Nat.sub_zero]
  ring

lemma tauRec_succ (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1) :
    tauRec SB hl (H + 1) =
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) *
        (wLevH SB.bank hl (H + 1) + tauRec SB hl H) := by
  obtain ⟨m, rfl⟩ : ∃ m, H = m + 1 := ⟨H - 1, by omega⟩
  have hlt : m + 1 < Depth.kk l + 1 := by omega
  simp [tauRec, hlt]

lemma tauRec_succ_eq_hcL (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) {H : ℕ}
    (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1) :
    tauRec SB hl (H + 1) =
      3 * 2 ^ Round.hcL l H * (wLevH SB.bank hl (H + 1) + tauRec SB hl H) :=
  tauRec_succ SB hl hH1 hHk

/-! ### Six-counter level resource bounds -/

/-- Six natural-number resource counters for a level circuit, separating local work, indicator
work (`2^Lr * 2^Lin`), linear read cost (`2^Lc`), and bilinear read volume
(`(2^Lr * 2^Lc) / log₂(2 + 2^Lc) * 2^Lin`). -/
structure LevelCost where
  T_loc    : ℕ
  G_loc    : ℕ
  W_loc    : ℕ
  indOps   : ℕ
  readTot  : ℕ
  readProd : ℕ

/-- Uniform width, Toffoli, and operation-count bounds of a level circuit with scratch width
`scrN` and label split `(Lr, Lc, Lin)`. -/
def LevelBounds (cost : LevelCost) (Lr Lc Lin scrN : ℕ) {ι : Type*} (c : Circ ι) : Prop :=
  scrN ≤ cost.W_loc + 4 * cost.indOps * (2 ^ Lr * 2 ^ Lin) + 4 * cost.readTot * 2 ^ Lc ∧
  c.tofCount ≤ cost.T_loc + 8 * cost.indOps * (2 ^ Lr * 2 ^ Lin) + 4 * cost.readTot * 2 ^ Lc ∧
  (c.opCount : ℝ) ≤ (cost.G_loc : ℝ) +
    32 * (cost.indOps : ℝ) * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) +
    120 * (cost.readTot : ℝ) * (2 : ℝ) ^ Lc +
    96 * (cost.readProd : ℝ) *
      (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin)

lemma LevelBounds.mono {c₁ c₂ : LevelCost} {Lr Lc Lin scrN : ℕ} {ι : Type*} {circ : Circ ι}
    (h : LevelBounds c₁ Lr Lc Lin scrN circ)
    (hT : c₁.T_loc ≤ c₂.T_loc) (hG : c₁.G_loc ≤ c₂.G_loc) (hW : c₁.W_loc ≤ c₂.W_loc)
    (hI : c₁.indOps ≤ c₂.indOps) (hRT : c₁.readTot ≤ c₂.readTot)
    (hRP : c₁.readProd ≤ c₂.readProd) :
    LevelBounds c₂ Lr Lc Lin scrN circ := by
  obtain ⟨hw, ht, hg⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_right (2 ^ Lr * 2 ^ Lin) (Nat.mul_le_mul_left 4 hI)
    have h2 := Nat.mul_le_mul_right (2 ^ Lc) (Nat.mul_le_mul_left 4 hRT)
    omega
  · have h1 := Nat.mul_le_mul_right (2 ^ Lr * 2 ^ Lin) (Nat.mul_le_mul_left 8 hI)
    have h2 := Nat.mul_le_mul_right (2 ^ Lc) (Nat.mul_le_mul_left 4 hRT)
    omega
  · have hlog : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Lc) :=
      Real.logb_pos (by norm_num) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc])
    have hG' : (c₁.G_loc : ℝ) ≤ (c₂.G_loc : ℝ) := Nat.cast_le.2 hG
    have hI' : (c₁.indOps : ℝ) ≤ (c₂.indOps : ℝ) := Nat.cast_le.2 hI
    have hRT' : (c₁.readTot : ℝ) ≤ (c₂.readTot : ℝ) := Nat.cast_le.2 hRT
    have hRP' : (c₁.readProd : ℝ) ≤ (c₂.readProd : ℝ) := Nat.cast_le.2 hRP
    have hterm1 : 32 * (c₁.indOps : ℝ) * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) ≤
        32 * (c₂.indOps : ℝ) * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) := by gcongr
    have hterm2 : 120 * (c₁.readTot : ℝ) * (2 : ℝ) ^ Lc ≤
        120 * (c₂.readTot : ℝ) * (2 : ℝ) ^ Lc := by gcongr
    have hterm3 : 96 * (c₁.readProd : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) ≤
        96 * (c₂.readProd : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
      have hfac : 0 ≤ ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          (2 : ℝ) ^ Lin := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hfac
    linarith

lemma LevelBounds.map {cost : LevelCost} {Lr Lc Lin scrN : ℕ} {ι κ : Type*}
    {c : Circ ι} (h : LevelBounds cost Lr Lc Lin scrN c) (f : ι → κ) :
    LevelBounds cost Lr Lc Lin scrN (c.map f) := by
  obtain ⟨hw, ht, hg⟩ := h
  refine ⟨hw, ?_, ?_⟩
  · rwa [Circ.tofCount_map]
  · rwa [Circ.opCount_map]

/-! ### Circuit wire frames -/

/-- Every gate and measurement in circuit `c` acts only on wires satisfying `U`. -/
def FrameC {ι : Type*} : Circ ι → (ι → Prop) → Prop
  | .stop, _ => True
  | .gate g c, U => (∀ w ∈ g.wires, U w) ∧ FrameC c U
  | .meas i c₀ c₁, U => U i ∧ FrameC c₀ U ∧ FrameC c₁ U

lemma FrameC.univ {ι : Type*} (c : Circ ι) : FrameC c (fun _ => True) := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨fun _ _ => trivial, ih⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨trivial, ih₀, ih₁⟩

lemma FrameC.mono {ι : Type*} {c : Circ ι} {U V : ι → Prop}
    (h : FrameC c U) (hUV : ∀ v, U v → V v) : FrameC c V := by
  induction c with
  | stop => trivial
  | gate g c ih => exact ⟨fun w hw => hUV w (h.1 w hw), ih h.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨hUV i h.1, ih₀ h.2.1, ih₁ h.2.2⟩

lemma FrameC.ofList {ι : Type*} {gs : List (Gate ι)} {U : ι → Prop}
    (h : Circ.Frame gs U) : FrameC (Circ.ofList gs) U := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    exact ⟨fun w hw => h g List.mem_cons_self w hw,
      ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩

lemma FrameC.seq {ι : Type*} {c₁ c₂ : Circ ι} {U : ι → Prop}
    (h₁ : FrameC c₁ U) (h₂ : FrameC c₂ U) : FrameC (c₁.seq c₂) U := by
  induction c₁ with
  | stop => exact h₂
  | gate g c ih => exact ⟨h₁.1, ih h₁.2⟩
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨h₁.1, ih₀ h₁.2.1, ih₁ h₁.2.2⟩

lemma FrameC.map {ι κ : Type*} {c : Circ ι} {U : ι → Prop} {V : κ → Prop} {f : ι → κ}
    (h : FrameC c U) (hf : ∀ v, U v → V (f v)) : FrameC (c.map f) V := by
  induction c with
  | stop => trivial
  | gate g c ih =>
    refine ⟨fun w hw => ?_, ih h.2⟩
    cases g <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.not_mem_nil,
      or_false] at hw <;> rcases hw with rfl | rfl | rfl <;>
      exact hf _ (h.1 _ (by simp [Gate.wires]))
  | meas i c₀ c₁ ih₀ ih₁ => exact ⟨hf i h.1, ih₀ h.2.1, ih₁ h.2.2⟩

lemma FrameC.circSeqFin {ι : Type*} {U : ι → Prop} :
    ∀ {n : ℕ} {c : Fin n → Circ ι}, (∀ i, FrameC (c i) U) → FrameC (circSeqFin c) U
  | 0, _, _ => trivial
  | _ + 1, c, hc => (hc 0).seq (FrameC.circSeqFin fun i => hc i.succ)

/-! ### Retained combined one-hot indicators and level wire placement -/

/-- Retained combined one-hot indicator invariant: `gIn (r, a)` equals `1` iff
`z ∘ labR = r ∧ z ∘ labIn = a`. -/
def GoodG {ι : Type*} {Lr Lin : ℕ}
    (labR : Fin Lr → ι) (labIn : Fin Lin → ι)
    (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (z : Bits ι) : Prop :=
  ∀ r a, z (gIn (r, a)) = decide (z ∘ labR = r ∧ z ∘ labIn = a)

lemma GoodG.symm_eq {ι : Type*} {Lr Lin : ℕ}
    {labR : Fin Lr → ι} {labIn : Fin Lin → ι}
    {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {z : Bits ι}
    (h : GoodG labR labIn gIn z) (r : Bits (Fin Lr)) (a : Bits (Fin Lin)) :
    z (gIn (r, a)) = decide (r = z ∘ labR ∧ a = z ∘ labIn) := by
  rw [h r a]
  exact decide_eq_decide.2 ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

lemma GoodG_indep {ι : Type*} {Lr Lin : ℕ}
    {labR : Fin Lr → ι} {labIn : Fin Lin → ι}
    {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {U : ι → Prop}
    (hR : ∀ i, ¬U (labR i)) (hIn : ∀ k, ¬U (labIn k)) (hG : ∀ p, ¬U (gIn p)) :
    Parity.Indep U (GoodG labR labIn gIn) := by
  intro z z' hzz
  have h1 : z ∘ labR = z' ∘ labR := funext fun i => hzz _ (hR i)
  have h2 : z ∘ labIn = z' ∘ labIn := funext fun k => hzz _ (hIn k)
  apply propext
  refine forall₂_congr fun r a => ?_
  rw [hzz _ (hG (r, a)), h1, h2]

/-- Wire domain of a level circuit at height `H` with split `(Lr, Lc, Lin)` and scratch `Fin scrN`:
* `.inl`: strictly read-only wires (`labR`, `labC`, `labIn`, `gIn`, `adj`, `en`),
* `.inr`: mutable wires (`targ : PW l H`, consumed `res`, clean `scr`). -/
abbrev LevDom {l : ℕ} (hl : 4095 ≤ l) (bank : BankFamily) (H Lr Lc Lin scrN : ℕ) : Type :=
  ((Fin Lr ⊕ Fin Lc ⊕ Fin Lin) ⊕ (Bits (Fin Lr) × Bits (Fin Lin)) ⊕ (Unit ⊕ Unit)) ⊕
  (PW l H ⊕ (Fin (nTrH hl H) × Fin 3 × Fin (wLevH bank hl H + wLevH bank hl H)) ⊕ Fin scrN)

/-- Injective placement of a level circuit's wires into an arbitrary ambient wire type `ι`. -/
structure LevWires {l : ℕ} (hl : 4095 ≤ l) (bank : BankFamily) (H Lr Lc Lin scrN : ℕ)
    (ι : Type) where
  e : LevDom hl bank H Lr Lc Lin scrN → ι
  inj : Function.Injective e

namespace LevWires

variable {l : ℕ} {hl : 4095 ≤ l} {bank : BankFamily} {H Lr Lc Lin scrN : ℕ} {ι : Type}

/-- Transport a level wire placement along any injective wire embedding. -/
def map {κ : Type} (W : LevWires hl bank H Lr Lc Lin scrN ι) (f : ι → κ)
    (hf : Function.Injective f) : LevWires hl bank H Lr Lc Lin scrN κ :=
  ⟨f ∘ W.e, hf.comp W.inj⟩

variable (W : LevWires hl bank H Lr Lc Lin scrN ι)

lemma ne_of {a b : LevDom hl bank H Lr Lc Lin scrN} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h => hab (W.inj h)

/-- Row label wires (read-only). -/
def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
/-- Column label wires (read-only). -/
def labC (j : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl j))))
/-- Internal label wires (read-only). -/
def labIn (k : Fin Lin) : ι := W.e (.inl (.inl (.inr (.inr k))))
/-- Combined split label `(labR, labC, labIn)` of length `Lr + Lc + Lin` (read-only). -/
def lab : Fin (Lr + Lc + Lin) → ι := Fin.append (Fin.append W.labR W.labC) W.labIn
/-- Retained combined one-hot indicators `gIn (r, a)` (read-only). -/
def gIn (p : Bits (Fin Lr) × Bits (Fin Lin)) : ι := W.e (.inl (.inr (.inl p)))
/-- Direction / adjoint flag wire (read-only). -/
def adj : ι := W.e (.inl (.inr (.inr (.inl ()))))
/-- Enable wire (read-only). -/
def en : ι := W.e (.inl (.inr (.inr (.inr ()))))
/-- Target persistent wires `PW l H = WW4 H ⊕ DW H`. -/
def targ (v : PW l H) : ι := W.e (.inr (.inl v))
/-- Pending phase-state registers (`nTrH hl H` triples × `3` calls × `2 * wLevH` qubits). -/
def res (i : Fin (nTrH hl H)) (d : Fin 3) (β : Fin (wLevH bank hl H + wLevH bank hl H)) : ι :=
  W.e (.inr (.inr (.inl (i, d, β))))
/-- Clean scratch slice `Fin scrN`. -/
def scr (s : Fin scrN) : ι := W.e (.inr (.inr (.inr s)))

/-- All wires belonging to this level placement. -/
def Touch (v : ι) : Prop := ∃ x, W.e x = v

/-- Mutable wires of this level placement (`targ ∪ res ∪ scr`). -/
def Mut (v : ι) : Prop := ∃ y, W.e (.inr y) = v

/-- Clean pending-state and scratch wires of this level placement. -/
def Clean (z : Bits ι) : Prop :=
  (∀ i d β, z (W.res i d β) = false) ∧ (∀ s, z (W.scr s) = false)

/-- Full input support invariant: retained combined indicators `GoodG` plus clean `res` and `scr`. -/
def Good (z : Bits ι) : Prop :=
  GoodG W.labR W.labIn W.gIn z ∧ W.Clean z

lemma mut_iff (v : ι) :
    W.Mut v ↔ (∃ x, W.targ x = v) ∨ (∃ i d β, W.res i d β = v) ∨ (∃ s, W.scr s = v) := by
  constructor
  · rintro ⟨y, rfl⟩
    rcases y with x | (⟨i, d, β⟩ | s)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (Or.inl ⟨i, d, β, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, rfl⟩)
  · rintro (⟨x, rfl⟩ | ⟨i, d, β, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr (.inl (i, d, β)), rfl⟩
    · exact ⟨.inr (.inr s), rfl⟩

lemma mut_imp_touch {v : ι} (h : W.Mut v) : W.Touch v := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨.inr y, rfl⟩

lemma targ_injective : Function.Injective W.targ := fun _ _ h => by
  have := W.inj h; simpa using this

lemma scr_injective : Function.Injective W.scr := fun _ _ h => by
  have := W.inj h; simpa using this

lemma gIn_injective : Function.Injective W.gIn := fun _ _ h => by
  have := W.inj h; simpa using this

lemma res_injective :
    ∀ i₁ d₁ β₁ i₂ d₂ β₂, W.res i₁ d₁ β₁ = W.res i₂ d₂ β₂ → i₁ = i₂ ∧ d₁ = d₂ ∧ β₁ = β₂ := by
  intro i₁ d₁ β₁ i₂ d₂ β₂ h
  have := W.inj h
  simpa using this

lemma labR_comp_lab (z : Bits ι) : Prop21.labR (z ∘ W.lab) = z ∘ W.labR := by
  funext i
  simp [Prop21.labR, LevWires.lab]

lemma labC_comp_lab (z : Bits ι) : Prop21.labC (z ∘ W.lab) = z ∘ W.labC := by
  funext j
  simp [Prop21.labC, LevWires.lab]

lemma labIn_comp_lab (z : Bits ι) : Prop21.labIn (z ∘ W.lab) = z ∘ W.labIn := by
  funext k
  simp [Prop21.labIn, LevWires.lab]

lemma labColReg_lab : Prop21.labColReg W.lab = W.labC := by
  funext j
  simp [Prop21.labColReg, LevWires.lab]

lemma joinRCI_lab_comp (z : Bits ι) :
    joinRCI (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn) = z ∘ W.lab := by
  rw [← W.labR_comp_lab z, ← W.labC_comp_lab z, ← W.labIn_comp_lab z]
  exact joinRCI_lab (z ∘ W.lab)

lemma lab_mem_inl (a : Fin (Lr + Lc + Lin)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin Lin, W.lab a = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun k => ?_) a
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i1
    · exact ⟨.inl i, by simp [LevWires.lab, LevWires.labR]⟩
    · exact ⟨.inr (.inl j), by simp [LevWires.lab, LevWires.labC]⟩
  · exact ⟨.inr (.inr k), by simp [LevWires.lab, LevWires.labIn]⟩

lemma lab_ne_res (a : Fin (Lr + Lc + Lin)) (i : Fin (nTrH hl H)) (d : Fin 3)
    (β : Fin (wLevH bank hl H + wLevH bank hl H)) : W.lab a ≠ W.res i d β := by
  obtain ⟨x, hx⟩ := W.lab_mem_inl a
  rw [hx]
  exact W.ne_of (by simp)

lemma adj_ne_res (i : Fin (nTrH hl H)) (d : Fin 3)
    (β : Fin (wLevH bank hl H + wLevH bank hl H)) : W.adj ≠ W.res i d β :=
  W.ne_of (by simp)

lemma en_ne_res (i : Fin (nTrH hl H)) (d : Fin 3)
    (β : Fin (wLevH bank hl H + wLevH bank hl H)) : W.en ≠ W.res i d β :=
  W.ne_of (by simp)

lemma good_map {κ : Type} (f : ι → κ) (hf : Function.Injective f) (z : Bits κ) :
    (W.map f hf).Good z ↔ W.Good (z ∘ f) := Iff.rfl

end LevWires

/-! ### Pending-state array reindexing helper -/

/-- Reindexing a `pendAll` product along any bijection `e : (Fin S₁ × Fin K₁) ≃ (Fin S₂ × Fin K₂)`
gives the exact same operator whenever registers are pairwise disjoint and disjoint from `lab`. -/
lemma pendAll_reindex {ι : Type} [Fintype ι] [DecidableEq ι] {L S₁ K₁ S₂ K₂ w : ℕ}
    (lab : Fin L → ι) (res₂ : Fin S₂ → Fin K₂ → Fin (w + w) → ι)
    (hres₂ : ∀ i₁ k₁ β₁ i₂ k₂ β₂,
      res₂ i₁ k₁ β₁ = res₂ i₂ k₂ β₂ → i₁ = i₂ ∧ k₁ = k₂ ∧ β₁ = β₂)
    (hlab : ∀ a i k β, lab a ≠ res₂ i k β)
    (e : Fin S₁ × Fin K₁ ≃ Fin S₂ × Fin K₂)
    (Q₂ : Bits (Fin L) → Fin S₂ → Fin K₂ → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    pendAll lab (fun i k => res₂ (e (i, k)).1 (e (i, k)).2)
      (fun u i k => Q₂ u (e (i, k)).1 (e (i, k)).2) =
    pendAll lab res₂ Q₂ := by
  have hperm : ((List.finRange S₁ ×ˢ List.finRange K₁).map e).Perm
      (List.finRange S₂ ×ˢ List.finRange K₂) := by
    have hnd1 := (List.nodup_finRange S₁).product (List.nodup_finRange K₁)
    have hnd2 := (List.nodup_finRange S₂).product (List.nodup_finRange K₂)
    rw [List.perm_ext_iff_of_nodup (hnd1.map e.injective) hnd2]
    intro p
    have hm1 : ∀ q : Fin S₁ × Fin K₁, q ∈ List.finRange S₁ ×ˢ List.finRange K₁ := fun q =>
      List.mem_product.2 ⟨List.mem_finRange q.1, List.mem_finRange q.2⟩
    have hm2 : ∀ q : Fin S₂ × Fin K₂, q ∈ List.finRange S₂ ×ˢ List.finRange K₂ := fun q =>
      List.mem_product.2 ⟨List.mem_finRange q.1, List.mem_finRange q.2⟩
    simp only [List.mem_map, hm1, hm2, true_and, iff_true]
    exact ⟨e.symm p, e.apply_symm_apply p⟩
  have h := pendAll_eq_perm hres₂ hlab Q₂ hperm
  simpa only [pendAll, List.map_map, Function.comp_def] using h

/-! ### Recursive elementary level contract `ElemLevel` -/

/-- Recursive elementary level contract at height `H` (`1 ≤ H ≤ kk l + 1`), parameterized by any
`CSF : CoherentSeedFam` and `SB : ScheduleBanks`.

* `scrN` depends ONLY on `(Lr, Lc, Lin)` (never on `P`, `E`, or `ι`).
* `build` is polymorphic in arbitrary ambient wire type `ι` and arbitrary injective placement
  `W : LevWires ... ι`, and returns an already-`Circ.Elem` circuit (no recursive `Circ.legal`).
* `build_records` holds for arbitrary supported input matrices `E` (`RecordsAre.map_of`-ready),
  with exact record weights `teleWeights (tauRec SB hl H)` and exact target
  `Colour.blk W.targ (fun z => Logical.execOp (Round.decU hl H (P ...)) (z W.adj) (z W.en)) * E`
  (leaving all read-only wires `labR, labC, labIn, gIn, adj, en`, clean `res`/`scr`, and all
  outer spectator wires preserved). -/
structure ElemLevel (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1) : Type 1 where
  mat : Round.FDesc (CSF.fam l) H → Fin (nTrH hl H) →
    Matrix (Fin (wLevH SB.bank hl H)) (Fin (wLevH SB.bank hl H)) (ZMod 2)
  cost : LevelCost
  scrN : ℕ → ℕ → ℕ → ℕ
  build : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) H)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank H Lr Lc Lin (scrN Lr Lc Lin) ι),
    Circ ι
  build_elem : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) H)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank H Lr Lc Lin (scrN Lr Lc Lin) ι),
    (build Lr Lc Lin P W).Elem
  build_bounds : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) H)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank H Lr Lc Lin (scrN Lr Lc Lin) ι),
    LevelBounds cost Lr Lc Lin (scrN Lr Lc Lin) (build Lr Lc Lin P W)
  build_records : ∀ (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) H)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : LevWires hl SB.bank H Lr Lc Lin (scrN Lr Lc Lin) ι)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits ι) Kc ℂ),
    (∀ z k, E z k ≠ 0 → W.Good z) →
    RecordsAre (build Lr Lc Lin P W)
      (pendAll W.lab W.res (fun u i _ =>
        Parity.blockQ (mat (P (labR u) (labC u) (labIn u)) i)) * E)
      (Colour.blk W.targ (fun z =>
        execOp
          (Round.decU hl H (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
          (z W.adj) (z W.en)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (tauRec SB hl H))

/-- Transporting `ElemLevel.build` along any injective wire embedding `f : ι → κ` preserves
`Elem`, `LevelBounds`, and `RecordsAre` via `W.map f hf`. -/
theorem ElemLevel.build_map_spec {CSF : CoherentSeedFam} {SB : ScheduleBanks}
    {l H : ℕ} {hl : 4095 ≤ l} {hH1 : 1 ≤ H} {hHk : H ≤ Depth.kk l + 1}
    (L : ElemLevel CSF SB hl H hH1 hHk) (Lr Lc Lin : ℕ)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) H)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : LevWires hl SB.bank H Lr Lc Lin (L.scrN Lr Lc Lin) ι)
    (f : ι → κ) (hf : Function.Injective f)
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits κ) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Good (z ∘ f)) :
    let W' := W.map f hf
    let c := L.build Lr Lc Lin P W'
    c.Elem ∧
    LevelBounds L.cost Lr Lc Lin (L.scrN Lr Lc Lin) c ∧
    RecordsAre c
      (pendAll W'.lab W'.res (fun u i _ =>
        Parity.blockQ (L.mat (P (labR u) (labC u) (labIn u)) i)) * E)
      (Colour.blk W'.targ (fun z =>
        execOp
          (Round.decU hl H (P (z ∘ W'.labR) (z ∘ W'.labC) (z ∘ W'.labIn)))
          (z W'.adj) (z W'.en)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (tauRec SB hl H)) :=
  ⟨L.build_elem Lr Lc Lin P (W.map f hf),
   L.build_bounds Lr Lc Lin P (W.map f hf),
   L.build_records Lr Lc Lin P (W.map f hf) E hE⟩

end Prop21

end Graded
