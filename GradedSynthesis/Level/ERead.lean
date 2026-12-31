import GradedSynthesis.Level.EPrep

/-!
# Table reads under an external label split into rows and columns (Section 7.5, Eqs. (221)–(222))

The external label is split into a row `i` (`L_r` bits) and a column `j` (`L_c` bits); the
internal label `y` has `L_i` bits. During an interval the combined indicators
`g (a, b) = [i = a][y = b]` are retained (`Ext.gPrep`), together with the column indicators
`C l = [j = l]`. A read of an instruction table `T a l b ∈ 𝔽₂^n` into a target register:

1. XORs, for every column `l`, the word `⊕_{a,b} g(a,b) T a l b = T i l y` (Eq. (221)) into a
   clean word register `wd (l, ·)`: one rectangular binary linear map (`Gray.xorMap`) from the
   `2^{L_r} 2^{L_i}` combined indicators into the `2^{L_c} n` word bits, with one clean auxiliary
   wire;
2. selects the word of column `j` by the Toffoli gates `C l ∧ wd (l, k) → tg k`;
3. repeats the linear map, which returns the words to zero.

* `Ext.extRead`; `Ext.listFn_extRead`: on inputs with correct row and column indicators, combined
  indicators `g (a, b) = R a ∧ [y = b]`, clean words and a clean auxiliary wire, the read XORs
  `T i j y` into the target and changes no other wire (`Ext.listFn_extRead_core` for one-hot
  indicators at a given label).
* `Ext.extRead_classical`, `Ext.elem_extRead`, `Ext.frame_extRead`.
* `Ext.tofCount_extRead`: exactly `2^{L_c} n` Toffoli gates.
* `Ext.length_extRead`, `Ext.opCount_extRead_le`: two linear maps (Eq. (227), each at most
  `9 (a b / log₂(2 + b) + b)` CNOT gates with `a = 2^{L_r} 2^{L_i}` and `b = 2^{L_c} n`) and the
  `2^{L_c} n` Toffoli gates; `Ext.length_readMap_le`, `Ext.length_extRead_le`: the same with the
  bound `⌈a / r⌉ · 3 b` uniform in the table, and `Ext.blockBound_le_logb` comparing the two.
* `Ext.readGood_gPrep`: after `Ext.gPrep` (with correct row and column indicators) the read
  conditions hold.
-/

open Matrix

namespace Graded

namespace Ext

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lr Lc Li n : ℕ}

/-! ### The circuit -/

/-- The enumeration of the pairs `(row, internal value)`: the explicit ranking (`Rk`), the row in
base two times `2^{L_i}` plus the internal value in base two. -/
def pairIdx (Lr Li : ℕ) : Fin (2 ^ Lr * 2 ^ Li) ≃ Bits (Fin Lr) × Bits (Fin Li) :=
  (Rk.eqvOfCard (α := Bits (Fin Lr) × Bits (Fin Li)) rfl).symm

/-- The binary matrix of the column words: entry `((l, k), (a, b))` is bit `k` of `T a l b`.
Rows are the word bits `(l, k)` (`LeafCall.rIdx`), columns the pairs `(a, b)` (`pairIdx`). -/
noncomputable def readMat (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n)) :
    Fin (2 ^ Lc * n) → Fin (2 ^ Lr * 2 ^ Li) → Bool := fun i j =>
  T (pairIdx Lr Li j).1 (LeafCall.rIdx Lc n i).1 (pairIdx Lr Li j).2 (LeafCall.rIdx Lc n i).2

/-- **The column words** (Eq. (222)): the linear map XOR-ing `⊕_{a,b} g(a,b) T a l b` into the word
`wd (l, ·)` of every column `l`, with block length `max 1 ⌊log₂ b⌋` for `b = 2^{L_c} n`. -/
noncomputable def readMap (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) :
    List (Gate ι) :=
  Gray.xorMap (max 1 (Nat.log 2 (2 ^ Lc * n))) (readMat T) (g ∘ pairIdx Lr Li)
    (wd ∘ LeafCall.rIdx Lc n) aux

/-- **Selecting the word of the column**: the Toffoli gates `C l ∧ wd (l, k) → tg k`. -/
noncomputable def selLayer (C : Bits (Fin Lc) → ι) (wd : Bits (Fin Lc) × Fin n → ι)
    (tg : Fin n → ι) : List (Gate ι) :=
  tofList (univL (Bits (Fin Lc) × Fin n)) (fun q => C q.1) wd (fun q => tg q.2)

/-- **A table read under an external label**: the column words, the selection of the word of the
column into the target, and the column words again. -/
noncomputable def extRead (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (tg : Fin n → ι) : List (Gate ι) :=
  readMap T g wd aux ++ selLayer C wd tg ++ readMap T g wd aux

/-- Wire assumptions for a read: injective word and target registers; the combined indicators,
the column indicators, the words, the auxiliary wire and the target pairwise disjoint as far as
the circuit writes them. -/
structure ReadOK (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
    (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (tg : Fin n → ι) : Prop where
  wd_inj : Function.Injective wd
  tg_inj : Function.Injective tg
  g_wd : ∀ p q, g p ≠ wd q
  g_aux : ∀ p, g p ≠ aux
  wd_aux : ∀ q, wd q ≠ aux
  C_wd : ∀ l q, C l ≠ wd q
  C_tg : ∀ l k, C l ≠ tg k
  wd_tg : ∀ q k, wd q ≠ tg k
  g_tg : ∀ p k, g p ≠ tg k
  aux_tg : ∀ k, aux ≠ tg k

/-! ### The column words -/

section Map

variable {T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n)}
  {g : Bits (Fin Lr) × Bits (Fin Li) → ι} {C : Bits (Fin Lc) → ι}
  {wd : Bits (Fin Lc) × Fin n → ι} {aux : ι} {tg : Fin n → ι}

omit [Fintype ι] in
lemma readMap_wd (h : ReadOK g C wd aux tg) (z : Bits ι) (ha : z aux = false)
    (q : Bits (Fin Lc) × Fin n) :
    Circ.listFn (readMap T g wd aux) z (wd q) =
      xor (z (wd q)) (Gray.matVec (readMat T) (z ∘ (g ∘ pairIdx Lr Li))
        ((LeafCall.rIdx Lc n).symm q)) := by
  have hy : Function.Injective (wd ∘ LeafCall.rIdx Lc n) :=
    h.wd_inj.comp (LeafCall.rIdx Lc n).injective
  have e := Gray.listFn_xorMap_comp_output (B := readMat T) (x := g ∘ pairIdx Lr Li)
    (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 (Nat.log 2 (2 ^ Lc * n)))) hy
    (fun _ _ => h.g_wd _ _) (fun _ => h.g_aux _) (fun _ => h.wd_aux _) z ha
  have e' := congrFun e ((LeafCall.rIdx Lc n).symm q)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, bxor] at e'
  exact e'

omit [Fintype ι] in
lemma readMap_of_not (h : ReadOK g C wd aux tg) (z : Bits ι) (ha : z aux = false) (v : ι)
    (hv : ∀ q, wd q ≠ v) : Circ.listFn (readMap T g wd aux) z v = z v :=
  Gray.listFn_xorMap_apply_of_ne
    (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 (Nat.log 2 (2 ^ Lc * n))))
    (h.wd_inj.comp (LeafCall.rIdx Lc n).injective) (fun _ _ => h.g_wd _ _) (fun _ => h.g_aux _)
    (fun _ => h.wd_aux _) z ha v fun _ => hv _

omit [Fintype ι] [DecidableEq ι] in
/-- **The column words of one-hot indicators** (Eq. (221)): if only `g x₀` is set, word bit
`(l, k)` is bit `k` of `T x₀.1 l x₀.2`. -/
lemma matVec_readMat_onehot (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
    (x₀ : Bits (Fin Lr) × Bits (Fin Li)) (i : Fin (2 ^ Lc * n)) :
    Gray.matVec (readMat T) (fun j => decide (pairIdx Lr Li j = x₀)) i =
      T x₀.1 (LeafCall.rIdx Lc n i).1 x₀.2 (LeafCall.rIdx Lc n i).2 := by
  have : (fun j => decide (pairIdx Lr Li j = x₀)) =
      fun j => decide (j = (pairIdx Lr Li).symm x₀) := by
    funext j
    congr 1
    exact propext (Equiv.apply_eq_iff_eq_symm_apply _)
  rw [this, Gray.matVec, dot_onehot, readMat, Equiv.apply_symm_apply]

end Map

/-! ### The read -/

section Read

variable {T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n)}
  {g : Bits (Fin Lr) × Bits (Fin Li) → ι} {C : Bits (Fin Lc) → ι}
  {wd : Bits (Fin Lc) × Fin n → ι} {aux : ι} {tg : Fin n → ι}

/-- **The read with one-hot indicators.** If the combined indicators are one-hot at `x₀`, the
column indicators one-hot at `c₀`, and the words and the auxiliary wire are clean, the read XORs
`T x₀.1 c₀ x₀.2` into the target and changes no other wire. -/
theorem listFn_extRead_core (h : ReadOK g C wd aux tg) (z : Bits ι)
    (x₀ : Bits (Fin Lr) × Bits (Fin Li)) (c₀ : Bits (Fin Lc))
    (hg : ∀ p, z (g p) = decide (p = x₀)) (hC : ∀ l, z (C l) = decide (l = c₀))
    (hw : ∀ q, z (wd q) = false) (ha : z aux = false) :
    Circ.listFn (extRead T g C wd aux tg) z = regSet tg (bxor (z ∘ tg) (T x₀.1 c₀ x₀.2)) z := by
  -- the words of one-hot indicators
  have hM : ∀ z' : Bits ι, (∀ p, z' (g p) = z (g p)) → ∀ q,
      Gray.matVec (readMat T) (z' ∘ (g ∘ pairIdx Lr Li)) ((LeafCall.rIdx Lc n).symm q) =
        T x₀.1 q.1 x₀.2 q.2 := by
    intro z' hz' q
    have : z' ∘ (g ∘ pairIdx Lr Li) = fun j => decide (pairIdx Lr Li j = x₀) := by
      funext j
      simp only [Function.comp_apply, hz', hg]
    rw [this, matVec_readMat_onehot, Equiv.apply_symm_apply]
  -- first linear map
  set z₁ := Circ.listFn (readMap T g wd aux) z with hz₁
  have h1w : ∀ q, z₁ (wd q) = T x₀.1 q.1 x₀.2 q.2 := fun q => by
    rw [hz₁, readMap_wd h z ha, hw, hM z (fun _ => rfl), Bool.false_xor]
  have h1o : ∀ v, (∀ q, wd q ≠ v) → z₁ v = z v := fun v hv => readMap_of_not h z ha v hv
  -- selection
  have hcS : ∀ p ∈ univL (Bits (Fin Lc) × Fin n), ∀ q ∈ univL (Bits (Fin Lc) × Fin n),
      C p.1 ≠ tg q.2 ∧ wd p ≠ tg q.2 := fun p _ q _ => ⟨h.C_tg _ _, h.wd_tg _ _⟩
  set z₂ := Circ.listFn (selLayer C wd tg) z₁ with hz₂
  have h2t : ∀ k, z₂ (tg k) = xor (z (tg k)) (T x₀.1 c₀ x₀.2 k) := by
    intro k
    rw [hz₂, selLayer, listFn_tofList _ _ _ _ hcS, h1o _ fun q => h.wd_tg q k,
      lxor_single (nodup_univL _) (mem_univL (c₀, k))]
    · simp only [decide_true, Bool.true_and]
      rw [h1o _ fun q => h.C_wd c₀ q |>.symm, hC, h1w]
      simp
    · intro q _ hq
      by_cases hk : q.2 = k
      · have hl : q.1 ≠ c₀ := fun hl => hq (Prod.ext hl hk)
        rw [h1o _ fun q' => (h.C_wd q.1 q').symm, hC, decide_eq_false hl]
        simp
      · simp [h.tg_inj.ne hk]
  have h2o : ∀ v, (∀ k, tg k ≠ v) → z₂ v = z₁ v := fun v hv =>
    listFn_tofList_of_not _ _ _ _ hcS z₁ v fun q _ => hv q.2
  -- second linear map
  have h2a : z₂ aux = false := by
    rw [h2o _ fun k hk => h.aux_tg k hk.symm, h1o _ fun q hq => h.wd_aux q hq, ha]
  have h2g : ∀ p, z₂ (g p) = z (g p) := fun p => by
    rw [h2o _ fun k hk => h.g_tg p k hk.symm, h1o _ fun q hq => h.g_wd p q hq.symm]
  set z₃ := Circ.listFn (readMap T g wd aux) z₂ with hz₃
  have hfn : Circ.listFn (extRead T g C wd aux tg) z = z₃ := by
    rw [extRead, Circ.listFn_append, Circ.listFn_append]
    rfl
  rw [hfn]
  apply Gray.eq_regSet_bxor h.tg_inj
  · intro k
    rw [hz₃, readMap_of_not h z₂ h2a _ fun q => h.wd_tg q k, h2t]
  · intro v hv
    by_cases hvw : ∃ q, wd q = v
    · obtain ⟨q, rfl⟩ := hvw
      rw [hz₃, readMap_wd h z₂ h2a, hM z₂ h2g, h2o _ hv, h1w, hw, Bool.xor_self]
    · push Not at hvw
      rw [hz₃, readMap_of_not h z₂ h2a v hvw, h2o v hv, h1o v hvw]

/-- The conditions on an input of a read: correct row and column indicators for the row bits
`yr` and the column bits `yc`, combined indicators `g (a, b) = R a ∧ [y = b]` for the internal
label bits `yi`, clean words and a clean auxiliary wire. -/
def ReadGood (yr : Fin Lr → ι) (yc : Fin Lc → ι) (yi : Fin Li → ι) (R : Bits (Fin Lr) → ι)
    (C : Bits (Fin Lc) → ι) (g : Bits (Fin Lr) × Bits (Fin Li) → ι)
    (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (z : Bits ι) : Prop :=
  (∀ a, z (R a) = decide (z ∘ yr = a)) ∧ (∀ l, z (C l) = decide (z ∘ yc = l)) ∧
    (∀ a b, z (g (a, b)) = (z (R a) && decide (z ∘ yi = b))) ∧ (∀ q, z (wd q) = false) ∧
    z aux = false

/-- **A table read under an external label** (Eq. (221)). On every input with correct row and
column indicators, combined indicators `g (a, b) = R a ∧ [y = b]`, clean words and a clean
auxiliary wire, the read XORs `T i j y` into the target, for the row `i`, the column `j` and the
internal label `y`, and changes no other wire. -/
theorem listFn_extRead (h : ReadOK g C wd aux tg) {yr : Fin Lr → ι} {yc : Fin Lc → ι}
    {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι} (z : Bits ι)
    (hz : ReadGood yr yc yi R C g wd aux z) :
    Circ.listFn (extRead T g C wd aux tg) z =
      regSet tg (bxor (z ∘ tg) (T (z ∘ yr) (z ∘ yc) (z ∘ yi))) z := by
  obtain ⟨hR, hC, hg, hw, ha⟩ := hz
  refine listFn_extRead_core h z (z ∘ yr, z ∘ yi) (z ∘ yc) ?_ ?_ hw ha
  · rintro ⟨a, b⟩
    rw [hg, hR]
    by_cases h1 : z ∘ yr = a
    · by_cases h2 : z ∘ yi = b
      · subst h1
        subst h2
        simp
      · have : (a, b) ≠ (z ∘ yr, z ∘ yi) := fun h => h2 (congrArg Prod.snd h).symm
        simp [h2, this]
    · have : (a, b) ≠ (z ∘ yr, z ∘ yi) := fun h => h1 (congrArg Prod.fst h).symm
      simp [h1, this]
  · intro l
    rw [hC]
    exact decide_eq_decide.2 eq_comm

/-- The target bits after the read: `tg k` holds its old value XOR bit `k` of `T i j y`. -/
lemma listFn_extRead_tg (h : ReadOK g C wd aux tg) {yr : Fin Lr → ι} {yc : Fin Lc → ι}
    {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι} (z : Bits ι)
    (hz : ReadGood yr yc yi R C g wd aux z) (k : Fin n) :
    Circ.listFn (extRead T g C wd aux tg) z (tg k) =
      xor (z (tg k)) (T (z ∘ yr) (z ∘ yc) (z ∘ yi) k) := by
  rw [listFn_extRead h z hz, regSet_apply_image h.tg_inj]
  rfl

/-- Every wire outside the target keeps its value. -/
lemma listFn_extRead_of_not (h : ReadOK g C wd aux tg) {yr : Fin Lr → ι} {yc : Fin Lc → ι}
    {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι} (z : Bits ι)
    (hz : ReadGood yr yc yi R C g wd aux z) (v : ι) (hv : ∀ k, tg k ≠ v) :
    Circ.listFn (extRead T g C wd aux tg) z v = z v := by
  rw [listFn_extRead h z hz, regSet_apply_of_not_mem]
  rintro ⟨k, hk⟩
  exact hv k hk

/-- **The indicators prepared by `gPrep` are ready for reads.** If the row and column indicators
are correct, the internal and combined indicators, the words and the auxiliary wire are clean, and
the label bits, the column indicators, the words and the auxiliary wire lie off the internal and
combined indicators, then after `gPrep` every read condition `ReadGood` holds. -/
theorem readGood_gPrep {yi : Fin Li → ι} {R : Bits (Fin Lr) → ι} {e : Bits (Fin Li) → ι}
    (hP : PrepOK yi R e g) {yr : Fin Lr → ι} {yc : Fin Lc → ι}
    (hoff : ∀ v, ((∃ i, yr i = v) ∨ (∃ i, yc i = v) ∨ (∃ i, yi i = v) ∨ (∃ l, C l = v) ∨
      (∃ q, wd q = v) ∨ v = aux) → (∀ b, e b ≠ v) ∧ ∀ p, g p ≠ v)
    (z : Bits ι) (he : ∀ b, z (e b) = false) (hg : ∀ p, z (g p) = false)
    (hR : ∀ a, z (R a) = decide (z ∘ yr = a)) (hC : ∀ l, z (C l) = decide (z ∘ yc = l))
    (hw : ∀ q, z (wd q) = false) (ha : z aux = false) :
    ReadGood yr yc yi R C g wd aux (Circ.listFn (gPrep yi R e g) z) := by
  obtain ⟨-, d2, d3⟩ := listFn_gPrep hP z he hg
  have off : ∀ v, ((∃ i, yr i = v) ∨ (∃ i, yc i = v) ∨ (∃ i, yi i = v) ∨ (∃ l, C l = v) ∨
      (∃ q, wd q = v) ∨ v = aux) → Circ.listFn (gPrep yi R e g) z v = z v :=
    fun v hv => d3 v (hoff v hv).1 (hoff v hv).2
  have e1 : Circ.listFn (gPrep yi R e g) z ∘ yr = z ∘ yr := funext fun i => off _ (Or.inl ⟨i, rfl⟩)
  have e2 : Circ.listFn (gPrep yi R e g) z ∘ yc = z ∘ yc :=
    funext fun i => off _ (Or.inr (Or.inl ⟨i, rfl⟩))
  have e3 : Circ.listFn (gPrep yi R e g) z ∘ yi = z ∘ yi :=
    funext fun i => off _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  have eR : ∀ a, Circ.listFn (gPrep yi R e g) z (R a) = z (R a) := fun a =>
    d3 _ (fun b hb => hP.R_e a b hb.symm) fun p hp => hP.R_g a p hp.symm
  refine ⟨fun a => ?_, fun l => ?_, fun a b => ?_, fun q => ?_, ?_⟩
  · rw [eR, e1, hR]
  · rw [off _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))), e2, hC]
  · rw [d2, eR, e3]
  · rw [off _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))))), hw]
  · rw [off _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ha]

end Read

/-! ### Resources -/

section Count

variable (T : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Li) → Bits (Fin n))
  (g : Bits (Fin Lr) × Bits (Fin Li) → ι) (C : Bits (Fin Lc) → ι)
  (wd : Bits (Fin Lc) × Fin n → ι) (aux : ι) (tg : Fin n → ι)

omit [Fintype ι] [DecidableEq ι] in
lemma card_word : Fintype.card (Bits (Fin Lc) × Fin n) = 2 ^ Lc * n := by
  simp [Fintype.card_prod]

omit [Fintype ι] [DecidableEq ι] in
lemma extRead_classical : ∀ x ∈ extRead T g C wd aux tg, Circ.Classical x := by
  intro x hx
  simp only [extRead, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact Gray.classical_of_mem_xorMap _ _ _ _ _ x hx
  · exact tofList_classical _ _ _ _ x hx
  · exact Gray.classical_of_mem_xorMap _ _ _ _ _ x hx

omit [Fintype ι] [DecidableEq ι] in
lemma elem_extRead (h : ReadOK g C wd aux tg) : (Circ.ofList (extRead T g C wd aux tg)).Elem := by
  apply Circ.elem_ofList
  intro x hx
  simp only [extRead, List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact (Gray.elem_of_mem_xorMap _ _ _ _ _ (fun _ => h.g_aux _) (fun _ => h.wd_aux _) x hx).2.1
  · exact elem_tofList _ _ _ _ (fun q _ => ⟨h.C_wd _ _, h.C_tg _ _, h.wd_tg _ _⟩) x hx
  · exact (Gray.elem_of_mem_xorMap _ _ _ _ _ (fun _ => h.g_aux _) (fun _ => h.wd_aux _) x hx).2.1

/-- The read acts only on the combined indicators, the column indicators, the words, the
auxiliary wire and the target. -/
lemma frame_extRead : Circ.Frame (extRead T g C wd aux tg) fun v =>
    (∃ p, g p = v) ∨ (∃ l, C l = v) ∨ (∃ q, wd q = v) ∨ v = aux ∨ ∃ k, tg k = v := by
  have hmap : Circ.Frame (readMap T g wd aux) fun v =>
      (∃ p, g p = v) ∨ (∃ l, C l = v) ∨ (∃ q, wd q = v) ∨ v = aux ∨ ∃ k, tg k = v := by
    intro x hx w hw
    rcases Gray.mem_xorMap _ _ _ _ _ x hx with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
      rcases hw with rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  refine (hmap.append ?_).append hmap
  exact frame_tofList _ _ _ _ _ fun q _ =>
    ⟨Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))⟩

omit [Fintype ι] [DecidableEq ι] in
lemma tof_readMap : ((readMap T g wd aux).map Gate.tof).sum = 0 := by
  rw [← Circ.tofCount_ofList]
  exact Gray.tofCount_xorMap _ _ _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- **Toffoli count of a read**: exactly `2^{L_c} n`, all in the selection of the column. -/
lemma tofCount_extRead : (Circ.ofList (extRead T g C wd aux tg)).tofCount = 2 ^ Lc * n := by
  have h0 : ((readMap T g wd aux).map Gate.tof).sum = 0 := tof_readMap T g wd aux
  rw [Circ.tofCount_ofList, extRead, List.map_append, List.map_append, List.sum_append,
    List.sum_append, h0, selLayer, tof_tofList, length_univL, card_word]
  simp

omit [Fintype ι] [DecidableEq ι] in
lemma length_extRead :
    (extRead T g C wd aux tg).length = 2 * (readMap T g wd aux).length + 2 ^ Lc * n := by
  rw [extRead, List.length_append, List.length_append, selLayer, length_tofList, length_univL,
    card_word]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- **A bound on the linear map uniform in the table**: at most `⌈a / r⌉ · 3 b` CNOT gates for
`a = 2^{L_r} 2^{L_i}`, `b = 2^{L_c} n` and the block length `r = max 1 ⌊log₂ b⌋`. -/
lemma length_readMap_le : (readMap T g wd aux).length ≤
    (2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * n) - 1) / Gray.blockLen (2 ^ Lc * n) *
      (3 * (2 ^ Lc * n)) :=
  Gray.length_xorMap_blockLen_le (readMat T) (g ∘ pairIdx Lr Li) (wd ∘ LeafCall.rIdx Lc n) aux

/-- The uniform bound of the linear map is at most `9 (a b / log₂(2 + b) + b)` (Eq. (227)). -/
lemma blockBound_le_logb (a b : ℕ) :
    (((a + Gray.blockLen b - 1) / Gray.blockLen b * (3 * b) : ℕ) : ℝ) ≤
      9 * ((a : ℝ) * b / Real.logb 2 (2 + b) + b) := by
  have hN : (a + Gray.blockLen b - 1) / Gray.blockLen b * Gray.blockLen b ≤ a + Gray.blockLen b :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have := Gray.mul_three_le_logb_of_mul_le (Gray.blockLen_pos b) (le_max_right 1 (Nat.log 2 b)) hN
  push_cast
  exact this

omit [Fintype ι] [DecidableEq ι] in
/-- **Operation count of a read, uniform in the table.** -/
lemma length_extRead_le : (extRead T g C wd aux tg).length ≤
    2 * ((2 ^ Lr * 2 ^ Li + Gray.blockLen (2 ^ Lc * n) - 1) / Gray.blockLen (2 ^ Lc * n) *
      (3 * (2 ^ Lc * n))) + 2 ^ Lc * n := by
  rw [length_extRead]
  have := length_readMap_le T g wd aux
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **Operation count of a read**: two rectangular linear maps with `a = 2^{L_r} 2^{L_i}` inputs
and `b = 2^{L_c} n` outputs (Eq. (227)) and `b` Toffoli gates. -/
lemma opCount_extRead_le :
    ((Circ.ofList (extRead T g C wd aux tg)).opCount : ℝ) ≤
      2 * (9 * (((2 ^ Lr * 2 ^ Li : ℕ) : ℝ) * ((2 ^ Lc * n : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * n : ℕ) : ℝ)) + ((2 ^ Lc * n : ℕ) : ℝ))) +
        ((2 ^ Lc * n : ℕ) : ℝ) := by
  rw [Circ.opCount_ofList, length_extRead]
  have hm := Gray.length_xorMap_le_logb (readMat T) (g ∘ pairIdx Lr Li)
    (wd ∘ LeafCall.rIdx Lc n) aux
  have e : (readMap T g wd aux).length =
      (Gray.xorMap (max 1 (Nat.log 2 (2 ^ Lc * n))) (readMat T) (g ∘ pairIdx Lr Li)
        (wd ∘ LeafCall.rIdx Lc n) aux).length := rfl
  rw [e]
  push_cast at hm ⊢
  linarith

end Count

end Ext

end Graded
