import GradedSynthesis.Level.ERead
import GradedSynthesis.Level.Word

/-!
# Seeds and correction words read under an external label (Section 7.5)

Two uses of the table read `Ext.extRead`:

* **Seed loaders.** `Ext.loadValid_extRead`: for any table `T a l b` of seeds, the read into the
  seed register of a word circuit is a valid seed loader (`Level.WordLay.LoadValid`) on the inputs
  satisfying `Ext.ReadGood`, provided the label bits, indicators, words and auxiliary wire lie
  off the word's wires.
* **Correction words.** A phase state of the matrix `Q x` of a label `x` is consumed with the
  correction word of the outcome `s`: the mask `(Q_x + Q_xᵀ) s` and the scalar bit `sᵀ Q_x s`
  (Eq. (160)). If `Q x` depends on the label only through its row, column and internal parts,
  `Q (z ∘ lab) = Q' i j y`, one read of the table `Ext.corrTab Q' s` (mask and scalar bit in one
  word of `m + 1` bits) loads the whole word: `Ext.extCorr_valid` gives a valid correction
  (`CorrValid`) via `wordCorr_valid`, on inputs satisfying `Ext.ReadGood` with a clean word
  register.

Counts: `Ext.tofCount_extCorr` (`2 · 2^{L_c} (m + 1)` Toffoli gates per correction) and
`Ext.length_extCorr` (two reads and the `m + 1` gates applying the word).

`Ext.records_extFeed`: the consumption of a phase state (Eq. (159), `RecordsAre.feedWith`) with
these corrections; `Ext.counts_extFeed`, `Ext.opCount_extFeed_le`: its Toffoli and operation
counts on every record.
-/

open Matrix

namespace Graded

namespace Ext

open Level Colour

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Lr Lc Li n : ℕ}

/-! ### The wires read besides the target -/

/-- The wires a read depends on besides its target: the label bits, the row, column and combined
indicators, the words and the auxiliary wire. -/
def CtxW (yr : Fin Lr → ι) (yc : Fin Lc → ι) (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι)
    (C : Bits (Fin Lc) → ι) (g : Bits (Fin Lr) × Bits (Fin Li) → ι)
    (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (v : ι) : Prop :=
  (∃ i, yr i = v) ∨ (∃ i, yc i = v) ∨ (∃ i, yi i = v) ∨ (∃ a, R a = v) ∨ (∃ l, C l = v) ∨
    (∃ p, g p = v) ∨ (∃ q, wd q = v) ∨ v = aux

section Ctx

variable {yr : Fin Lr → ι} {yc : Fin Lc → ι} {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι}
  {C : Bits (Fin Lc) → ι} {g : Bits (Fin Lr) × Bits (Fin Li) → ι}
  {wd : Bits (Fin Lc) × Fin n → ι} {aux : ι}

omit [Fintype ι] [DecidableEq ι] in
/-- The input condition of a read depends only on the wires `CtxW`. -/
lemma readGood_congr {z z' : Bits ι}
    (h : ∀ v, CtxW yr yc yi R C g wd aux v → z v = z' v) :
    ReadGood yr yc yi R C g wd aux z = ReadGood yr yc yi R C g wd aux z' := by
  have e1 : z ∘ yr = z' ∘ yr := funext fun i => h _ (Or.inl ⟨i, rfl⟩)
  have e2 : z ∘ yc = z' ∘ yc := funext fun i => h _ (Or.inr (Or.inl ⟨i, rfl⟩))
  have e3 : z ∘ yi = z' ∘ yi := funext fun i => h _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have e4 : ∀ a, z (R a) = z' (R a) := fun a =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  have e5 : ∀ l, z (C l) = z' (C l) := fun l =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
  have e6 : ∀ p, z (g p) = z' (g p) := fun p =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))))
  have e7 : ∀ q, z (wd q) = z' (wd q) := fun q =>
    h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))))))
  have e8 : z aux = z' aux := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  simp only [ReadGood, e1, e2, e3, e4, e5, e6, e7, e8]

omit [Fintype ι] [DecidableEq ι] in
lemma extend_apply_off {α : Type*} {pl : α → ι} (v : Bits α) (z : Bits ι) {w : ι}
    (hw : ∀ x, pl x ≠ w) : Function.extend pl v z w = z w :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hw x hx

end Ctx

/-! ### Seed loaders -/

/-- **A seed loader through an external read.** For any table `Ts` of seeds, the read of `Ts`
into the seed register of a word circuit is a valid seed loader for the seed `Ts i j y` of the
row `i`, the column `j` and the internal label `y`, on the inputs satisfying `ReadGood`, provided
the label bits, the indicators, the words and the auxiliary wire lie off the word's wires. -/
theorem loadValid_extRead {u β t : ℕ} (Lw : WordLay ι u β t)
    (Ts : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin (Walsh.WG.rW u β t)))
    {yr : Fin Lr → ι} {yc : Fin Lc → ι} {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι}
    {C : Bits (Fin Lc) → ι} {g : Bits (Fin Lr) × Bits (Fin Li) → ι}
    {wd : Bits (Fin Lc) × Fin (Walsh.WG.rW u β t) → ι} {aux : ι}
    (h : ReadOK g C wd aux Lw.sd) (hoff : ∀ x, ¬CtxW yr yc yi R C g wd aux (Lw.pl x)) :
    Lw.LoadValid (extRead Ts g C wd aux Lw.sd) (fun z => Ts (z ∘ yr) (z ∘ yc) (z ∘ yi))
      (ReadGood yr yc yi R C g wd aux) where
  classical := extRead_classical Ts g C wd aux Lw.sd
  fn := fun z hz => listFn_extRead h z hz
  readsT := by
    intro z v
    have hoff' : ∀ w, CtxW yr yc yi R C g wd aux w → ∀ x, Lw.pl x ≠ w :=
      fun w hw x hx => hoff x (hx ▸ hw)
    have e1 : Function.extend Lw.pl v z ∘ yr = z ∘ yr :=
      funext fun i => extend_apply_off v z (hoff' _ (Or.inl ⟨i, rfl⟩))
    have e2 : Function.extend Lw.pl v z ∘ yc = z ∘ yc :=
      funext fun i => extend_apply_off v z (hoff' _ (Or.inr (Or.inl ⟨i, rfl⟩)))
    have e3 : Function.extend Lw.pl v z ∘ yi = z ∘ yi :=
      funext fun i => extend_apply_off v z (hoff' _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
    show Ts _ _ _ = Ts _ _ _
    rw [e1, e2, e3]
  readsG := by
    intro z v
    exact readGood_congr fun w hw =>
      extend_apply_off v z fun x hx => hoff x (hx ▸ hw)

/-! ### Correction words -/

/-- The correction word of outcome `s` for the matrix `Q a l b` of the label `(a, l, b)`: the
mask `(Q + Qᵀ) s` followed by the scalar bit `sᵀ Q s`. -/
def corrTab {m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (a : Bits (Fin Lr)) (l : Bits (Fin Lc)) (b : Bits (Fin Li)) :
    Bits (Fin (m + 1)) :=
  Fin.append (matVecBits (Q a l b + (Q a l b)ᵀ) s) fun _ => decide (zquad (Q a l b) s = 1)

/-- **The loader of the correction word** of outcome `s`: a read of `corrTab Q s` into the word
register `c` followed by the scalar wire `c₀`. -/
noncomputable def corrLoad {m : ℕ}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι)
    (s : Bits (Fin m)) : List (Gate ι) :=
  extRead (corrTab Q s) g C wd aux (Fin.append c fun _ => c₀)

omit [Fintype ι] [DecidableEq ι] in
/-- The word register followed by the scalar wire is injective. -/
lemma append_injective {m : ℕ} {c : Fin m → ι} (hc : Function.Injective c) {c₀ : ι}
    (h : ∀ k, c k ≠ c₀) : Function.Injective (Fin.append c fun _ : Fin 1 => c₀) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i' =>
    induction j using Fin.addCases with
    | left j' =>
      simp only [Fin.append_left] at hij
      rw [hc hij]
    | right j' =>
      simp only [Fin.append_left, Fin.append_right] at hij
      exact absurd hij (h i')
  | right i' =>
    induction j using Fin.addCases with
    | left j' =>
      simp only [Fin.append_left, Fin.append_right] at hij
      exact absurd hij.symm (h j')
    | right j' => rw [Subsingleton.elim i' j']

/-- **A valid correction read under an external label.** Let the matrix of the label `x` on the
wires `lab` depend only on the row, column and internal parts, `Qx (z ∘ lab) = Q i j y`. On the
inputs satisfying `ReadGood` with a clean word register `(c, c₀)`, the word-register correction
whose loader reads `corrTab Q s` applies the correction of outcome `s` (Eq. (160)), provided the
data register `o` avoids `(c, c₀)`. -/
theorem extCorr_valid {m L : ℕ} {lab : Fin L → ι} {o : Fin m → ι}
    {Qx : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    {yr : Fin Lr → ι} {yc : Fin Lc → ι} {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι}
    {C : Bits (Fin Lc) → ι} {g : Bits (Fin Lr) × Bits (Fin Li) → ι}
    {wd : Bits (Fin Lc) × Fin (m + 1) → ι} {aux : ι} {c : Fin m → ι} {c₀ : ι}
    (hQ : ∀ z : Bits ι, Qx (z ∘ lab) = Q (z ∘ yr) (z ∘ yc) (z ∘ yi))
    (h : ReadOK g C wd aux (Fin.append c fun _ => c₀))
    (ho : ∀ k k', o k ≠ Fin.append c (fun _ : Fin 1 => c₀) k') :
    CorrValid (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o) lab o Qx
      (fun z => ReadGood yr yc yi R C g wd aux z ∧ (∀ k, z (c k) = false) ∧ z c₀ = false) := by
  apply wordCorr_valid (fun s => extRead_classical _ _ _ _ _ _)
  rintro s z ⟨hz, hc, hc₀⟩
  refine ⟨?_, ?_, ?_⟩
  · funext k
    have key := listFn_extRead_tg (T := corrTab Q s) h z hz (Fin.castAdd 1 k)
    simp only [Fin.append_left, hc, Bool.false_xor, corrTab] at key
    rw [Function.comp_apply, Circ.corrMask, hQ]
    exact key
  · have key := listFn_extRead_tg (T := corrTab Q s) h z hz (Fin.natAdd m 0)
    simp only [Fin.append_right, hc₀, Bool.false_xor, corrTab] at key
    rw [Circ.corrBit, hQ]
    exact key
  · funext k
    exact listFn_extRead_of_not h z hz (o k) fun k' hk' => ho k k' hk'.symm

/-! ### Resources of a correction -/

section Count

variable {m : ℕ}
  (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
  (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
  (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)

omit [Fintype ι] [DecidableEq ι] in
/-- **Toffoli gates of a correction**: the loader and its reversal, `2^{L_c} (m + 1)` each. -/
lemma tofCount_extCorr (s : Bits (Fin m)) :
    (Circ.ofList (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o s)).tofCount =
      2 * (2 ^ Lc * (m + 1)) := by
  have h1 := tofCount_extRead (corrTab Q s) g C wd aux (Fin.append c fun _ => c₀)
  rw [Circ.tofCount_ofList] at h1
  have h2 : ((Circ.wordApply c c₀ o).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [Circ.wordApply, List.map_append, List.map_map, List.mem_append, List.mem_map,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨k, -, rfl⟩ | rfl <;> rfl
  rw [Circ.tofCount_ofList, Circ.wordCorr, List.map_append, List.map_append, List.sum_append,
    List.sum_append, List.map_reverse, List.sum_reverse, corrLoad, h1, h2]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **Gates of a correction**: the loader and its reversal, and the `m + 1` gates applying the
word. -/
lemma length_extCorr (s : Bits (Fin m)) :
    (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o s).length =
      2 * (2 * (readMap (corrTab Q s) g wd aux).length + 2 ^ Lc * (m + 1)) + (m + 1) := by
  rw [length_wordCorr, corrLoad, length_extRead]

omit [Fintype ι] [DecidableEq ι] in
/-- **Operation count of a correction** with the asymptotic bound of the linear maps
(`a = 2^{L_r} 2^{L_i}` inputs, `b = 2^{L_c} (m + 1)` outputs). -/
lemma opCount_extCorr_le (s : Bits (Fin m)) :
    ((Circ.ofList (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o s)).opCount : ℝ) ≤
      2 * (2 * (9 * (((2 ^ Lr * 2 ^ Li : ℕ) : ℝ) * ((2 ^ Lc * (m + 1) : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * (m + 1) : ℕ) : ℝ)) + ((2 ^ Lc * (m + 1) : ℕ) : ℝ))) +
        ((2 ^ Lc * (m + 1) : ℕ) : ℝ)) + (m + 1) := by
  have h := opCount_extRead_le (corrTab Q s) g C wd aux (Fin.append c fun _ => c₀)
  rw [Circ.opCount_ofList] at h
  rw [Circ.opCount_ofList, length_wordCorr, corrLoad]
  push_cast at h ⊢
  linarith

/-! ### Consuming a phase state with corrections read under an external label -/

/-- **Consuming a phase state with corrections read under an external label** (Eq. (159)). For an
input supported on a clean resource register, the read conditions and a clean word register, each
of the `2^{2w}` records of the consumption acts as `2^{-w} Σ_x |x⟩⟨x| ⊗ D_{Q_x}` on the data
register `o`, with the resource reset. -/
theorem records_extFeed {w L : ℕ} {lab : Fin L → ι} {r o : Fin (w + w) → ι}
    (W : FeedWires r o lab) {Qx : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)}
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) →
      Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2))
    {yr : Fin Lr → ι} {yc : Fin Lc → ι} {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι}
    {C : Bits (Fin Lc) → ι} {g : Bits (Fin Lr) × Bits (Fin Li) → ι}
    {wd : Bits (Fin Lc) × Fin (w + w + 1) → ι} {aux : ι} {c : Fin (w + w) → ι} {c₀ : ι}
    (hQ : ∀ z : Bits ι, Qx (z ∘ lab) = Q (z ∘ yr) (z ∘ yc) (z ∘ yi))
    (h : ReadOK g C wd aux (Fin.append c fun _ => c₀))
    (ho : ∀ k k', o k ≠ Fin.append c (fun _ : Fin 1 => c₀) k')
    {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r = bzero ∧ (ReadGood yr yc yi R C g wd aux z ∧
      (∀ k, z (c k) = false) ∧ z c₀ = false)) :
    RecordsAre (Circ.feedWith r o (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o))
      (selQ lab r Qx * Circ.listOp (Circ.hReg r) * E) (selQ lab o Qx * E) 1 (teleWeights w) :=
  RecordsAre.feedWith W Qx (extCorr_valid Q hQ h ho) hE

omit [Fintype ι] [DecidableEq ι] in
/-- **Resources of the consumption**: at most `2 · 2^{L_c} (m + 1)` Toffoli gates on every record,
and at most `m + 2m + B` operations, where `B = 2 (2 ⌈a / r⌉ 3 b + b) + (m + 1)` bounds every
correction (`a = 2^{L_r} 2^{L_i}`, `b = 2^{L_c} (m + 1)`, `r = max 1 ⌊log₂ b⌋`). -/
lemma counts_extFeed {m : ℕ} (r o : Fin m → ι)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) :
    (Circ.feedWith r o (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o)).tofCount ≤
        2 * (2 ^ Lc * (m + 1)) ∧
      (Circ.feedWith r o (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o)).opCount ≤
        m + (2 * m + (2 * (2 * ((2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * (m + 1)) - 1) /
          Gray.blockLen (2 ^ Lc * (m + 1)) * (3 * (2 ^ Lc * (m + 1)))) + 2 ^ Lc * (m + 1)) +
            (m + 1))) := by
  refine ⟨tofCount_feedWith_le r o _ _ fun s => ?_, opCount_feedWith_le r o _ _ fun s => ?_⟩
  · rw [← Circ.tofCount_ofList, tofCount_extCorr]
  · rw [length_wordCorr, corrLoad]
    have := length_extRead_le (corrTab Q s) g C wd aux (Fin.append c fun _ => c₀)
    omega

omit [Fintype ι] [DecidableEq ι] in
/-- The operation count of the consumption with the asymptotic bound of the linear maps
(Eq. (227)). -/
lemma opCount_extFeed_le {m : ℕ} (r o : Fin m → ι)
    (Q : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Matrix (Fin m) (Fin m) (ZMod 2))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin (m + 1) → ι) (aux : ι) (c : Fin m → ι) (c₀ : ι) :
    ((Circ.feedWith r o (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o)).opCount : ℝ) ≤
      (3 * m : ℕ) + 2 * (2 * (9 * (((2 ^ Lr * 2 ^ Li : ℕ) : ℝ) * ((2 ^ Lc * (m + 1) : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * (m + 1) : ℕ) : ℝ)) + ((2 ^ Lc * (m + 1) : ℕ) : ℝ))) +
          ((2 ^ Lc * (m + 1) : ℕ) : ℝ)) + ((m + 1 : ℕ) : ℝ) := by
  have h1 := (counts_extFeed r o Q g C wd aux c c₀).2
  have h2 := blockBound_le_logb (2 ^ Lr * 2 ^ Li) (2 ^ Lc * (m + 1))
  have h3 : ((Circ.feedWith r o (Circ.wordCorr (corrLoad Q g C wd aux c c₀) c c₀ o)).opCount : ℝ) ≤
      ((m + (2 * m + (2 * (2 * ((2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * (m + 1)) - 1) /
          Gray.blockLen (2 ^ Lc * (m + 1)) * (3 * (2 ^ Lc * (m + 1)))) + 2 ^ Lc * (m + 1)) +
            (m + 1))) : ℕ) : ℝ) := by exact_mod_cast h1
  set N := (2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * (m + 1)) - 1) /
    Gray.blockLen (2 ^ Lc * (m + 1)) * (3 * (2 ^ Lc * (m + 1))) with hN
  push_cast at h2 h3 ⊢
  linarith

end Count

end Ext

end Graded
