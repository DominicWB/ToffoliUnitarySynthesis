import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Semantics.Decoder

/-!
# External-grid table reads (`extRead`) and `Circ.wordCorr` bridge (Section 7.5)

* `extRead`: given combined one-hot indicators `g : Bits (Fin Lr) × Bits (Fin Lin) → ι`,
  binary column register `lc : Fin Lc → ι`, clean column indicators `ec`, clean workspace `W`,
  clean ancilla `acc`, and destination `dst : Fin K → ι`, computes `dst ← dst ⊕ f r₀ lc a₀` via:
  1. `Circ.decoder Lc lc ec` (handles `Lc = 0` via `Gate.x`),
  2. `dfsLinMap (g ∘ eIn) (W ∘ eOut) acc (extMat f)` (`0` Toffolis),
  3. `ctrlXor ec W dst` (`2^Lc * K` Toffoli gates),
  4. reverse of steps 1–2.
  Every gate is directly `Gate.Elem`, with at most `2^Lc * K + 2 * 2^Lc` Toffoli gates and
  length `≤ 48 * ((2^Lr * 2^Lc) / log₂(2 + 2^Lc) * (2^Lin * K) + 2^Lc * K) + 10 * 2^Lc * (K + 1)`.
* `extCorr` / `extRead_corrValid`: bridges `extRead` (at `K = m + 1`) to `Circ.wordCorr` and
  `wordCorr_valid` (`Semantics/PhaseFeed.lean`), locally legalizing only the `m + 1` gates of
  `Circ.wordApply` so `extCorr` is directly `Gate.Elem` without any factor-of-3 blowup on
  `extRead`.
-/

open Matrix

namespace Graded.Prop21

/-! ### Explicit computable index equivalences -/

section Equivs

/-- Explicit equivalence `Fin 2 ≃ Bool`. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i.1 = 1)
  invFun b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- Explicit computable equivalence `Fin (2 ^ k) ≃ Bits (Fin k)`. -/
def bitsEquivFin : (k : ℕ) → Fin (2 ^ k) ≃ Bits (Fin k)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => ⟨0, by decide⟩
      left_inv := fun i => by fin_cases i; rfl
      right_inv := fun b => funext fun i => i.elim0 }
  | k + 1 =>
    (finCongr (by rw [pow_succ, mul_comm])).trans <|
      finProdFinEquiv.symm.trans <|
        (Equiv.prodCongr finTwoEquivBool (bitsEquivFin k)).trans
          (Fin.consEquiv fun _ => Bool)

/-- Canonical bijection `Fin (2^Lr * 2^Lin) ≃ Bits (Fin Lr) × Bits (Fin Lin)`. -/
def eIn (Lr Lin : ℕ) : Fin (2 ^ Lr * 2 ^ Lin) ≃ Bits (Fin Lr) × Bits (Fin Lin) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (bitsEquivFin Lr) (bitsEquivFin Lin))

/-- Canonical bijection `Fin (2^Lc * K) ≃ Bits (Fin Lc) × Fin K`. -/
def eOut (Lc K : ℕ) : Fin (2 ^ Lc * K) ≃ Bits (Fin Lc) × Fin K :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (bitsEquivFin Lc) (Equiv.refl (Fin K)))

end Equivs

/-! ### Decoder elementary/count lemmas and `xorVal` helpers -/

section DecoderHelpers

variable {ι : Type*}

lemma decoder_elem : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    Function.Injective e → (∀ i a, x i ≠ e a) →
    ∀ g ∈ Circ.decoder k x e, g.Elem
  | 0, _, _, _, _ => by
    intro g hg
    simp only [Circ.decoder, List.mem_singleton] at hg
    subst hg
    trivial
  | k + 1, x, e, he, hxe => by
    intro g hg
    simp only [Circ.decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with hg | ⟨a, -, rfl | rfl⟩
    · exact decoder_elem k (fun i => x i.succ) (fun a => e (Fin.cons false a))
        (fun a b h => Fin.cons_right_injective _ (he h)) (fun i a => hxe i.succ _) g hg
    · have h01 : e (Fin.cons false a) ≠ e (Fin.cons true a) := by
        intro h
        have := congrFun (he h) 0
        simp at this
      exact ⟨(hxe 0 _).symm, h01, hxe 0 _⟩
    · intro h
      have := congrFun (he h) 0
      simp at this

lemma length_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    (Circ.decoder k x e).length = 2 * 2 ^ k - 1
  | 0, _, _ => by simp [Circ.decoder]
  | k + 1, x, e => by
    simp only [Circ.decoder, List.length_append, List.length_flatMap, length_decoder k]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      length_allBits, smul_eq_mul]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma tof_decoder (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι) :
    ((Circ.decoder k x e).map Gate.tof).sum = 2 ^ k - 1 := by
  induction k with
  | zero => simp [Circ.decoder, Gate.tof]
  | succ k ih =>
    simp only [Circ.decoder, List.map_append, List.sum_append, ih, Circ.sum_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
    rw [List.map_const', List.sum_replicate, length_allBits]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [smul_eq_mul, mul_one, Nat.add_zero, zero_add]
    rw [pow_succ]
    omega

lemma bv_xorVal_prop [DecidableEq ι] (gs : List (ι × ι × ι)) (z : Bits ι) (v : ι) :
    bv (Circ.xorVal gs z v) =
      (gs.map fun g => if g.2.2 = v then bv (z g.1) * bv (z g.2.1) else 0).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circ.xorVal, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    split_ifs
    · rw [bv_xor, bv_and]
    · simp

lemma xorVal_eq_false_of_ne [DecidableEq ι] (gs : List (ι × ι × ι)) (z : Bits ι) (v : ι)
    (hv : ∀ g ∈ gs, g.2.2 ≠ v) : Circ.xorVal gs z v = false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [Circ.xorVal, List.foldr_cons]
    rw [if_neg (hv g List.mem_cons_self)]
    exact ih fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')

lemma sum_allBits_list {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Bits (Fin k) → M) :
    ((allBits k).map f).sum = ∑ a, f a := by
  rw [← List.sum_toFinset f (nodup_allBits k)]
  congr 1
  ext a
  simp [mem_allBits]

lemma sum_flatMap_eq {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

end DecoderHelpers

/-! ### `extRead` construction and specification -/

section ExtRead

variable {ι : Type*} {Lr Lc Lin K : ℕ}

/-- Matrix representation of `f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)`
for `dfsLinMap`, indexed by `eOut Lc K` (rows) and `eIn Lr Lin` (columns). -/
def extMat (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    Matrix (Fin (2 ^ Lc * K)) (Fin (2 ^ Lr * 2 ^ Lin)) (ZMod 2) :=
  Matrix.of fun outIdx inIdx =>
    bv (f (eIn Lr Lin inIdx).1 (eOut Lc K outIdx).1 (eIn Lr Lin inIdx).2 (eOut Lc K outIdx).2)

/-- Controlled-XOR Toffoli triples `(ec c, W (c, k), dst k)`. -/
def ctrlXorTriples (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (dst : Fin K → ι) :
    List (ι × ι × ι) :=
  (allBits Lc).flatMap fun c => (List.finRange K).map fun k => (ec c, W (c, k), dst k)

/-- Controlled-XOR layer: `dst k ← dst k ⊕ (ec c ∧ W (c, k))` for all `c, k`. -/
def ctrlXor (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (dst : Fin K → ι) :
    List (Gate ι) :=
  (ctrlXorTriples ec W dst).map Circ.tofOf

/-- Forward (compute) half of `extRead`: decode `lc → ec`, then `dfsLinMap` from `g` into `W`. -/
def extReadFwd (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) : List (Gate ι) :=
  Circ.decoder Lc lc ec ++ dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)

/-- **External-grid table read** (Section 7.5): decodes `lc` into `ec`, writes all
column candidates into `W` via `dfsLinMap`, XORs the selected column into `dst` via `ctrlXor`,
and uncomputes `W`, `acc`, and `ec`. -/
def extRead (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) : List (Gate ι) :=
  extReadFwd g lc ec W acc f ++ ctrlXor ec W dst ++ (extReadFwd g lc ec W acc f).reverse

/-- Wire distinctness assumptions for `extRead`. -/
structure ExtReadWires (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι) :
    Prop where
  hec : Function.Injective ec
  hW : Function.Injective W
  hdst : Function.Injective dst
  hlc_ec : ∀ i c, lc i ≠ ec c
  hg_ec : ∀ p c, g p ≠ ec c
  hg_W : ∀ p q, g p ≠ W q
  hg_acc : ∀ p, g p ≠ acc
  hg_dst : ∀ p k, g p ≠ dst k
  hlc_dst : ∀ i k, lc i ≠ dst k
  hec_W : ∀ c q, ec c ≠ W q
  hec_acc : ∀ c, ec c ≠ acc
  hec_dst : ∀ c k, ec c ≠ dst k
  hW_acc : ∀ q, W q ≠ acc
  hW_dst : ∀ q k, W q ≠ dst k
  hacc_dst : ∀ k, acc ≠ dst k

lemma extReadFwd_classical [Fintype ι] [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ∀ x ∈ extReadFwd g lc ec W acc f, Circ.Classical x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact Circ.decoder_classical _ _ _ x hx
  · exact dfsLinMap_classical _ _ _ _ x hx

lemma extRead_classical [Fintype ι] [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ∀ x ∈ extRead g lc ec W acc dst f, Circ.Classical x := by
  intro x hx
  simp only [extRead, List.mem_append, List.mem_reverse] at hx
  rcases hx with (hx | hx) | hx
  · exact extReadFwd_classical g lc ec W acc f x hx
  · exact Circ.xorLayer_classical _ x hx
  · exact extReadFwd_classical g lc ec W acc f x hx

lemma extReadFwd_elem {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lc : Fin Lc → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin K → ι} {acc : ι} {dst : Fin K → ι}
    (hw : ExtReadWires g lc ec W acc dst)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ∀ x ∈ extReadFwd g lc ec W acc f, x.Elem := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact decoder_elem Lc lc ec hw.hec hw.hlc_ec x hx
  · exact dfsLinMap_elem (extMat f) (fun j => hw.hg_acc _) (fun r => hw.hW_acc _) x hx

lemma extRead_elem {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lc : Fin Lc → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin K → ι} {acc : ι} {dst : Fin K → ι}
    (hw : ExtReadWires g lc ec W acc dst)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ∀ x ∈ extRead g lc ec W acc dst f, x.Elem := by
  intro x hx
  simp only [extRead, List.mem_append, List.mem_reverse] at hx
  rcases hx with (hx | hx) | hx
  · exact extReadFwd_elem hw f x hx
  · simp only [ctrlXor, ctrlXorTriples, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and] at hx
    obtain ⟨_, ⟨c, -, k, rfl⟩, rfl⟩ := hx
    exact ⟨hw.hec_W c (c, k), hw.hec_dst c k, hw.hW_dst (c, k) k⟩
  · exact extReadFwd_elem hw f x hx

lemma extReadFwd_frame [Fintype ι] [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    Circ.Frame (extReadFwd g lc ec W acc f)
      (fun w => (∃ p, g p = w) ∨ (∃ i, lc i = w) ∨ (∃ c, ec c = w) ∨
        (∃ q, W q = w) ∨ w = acc) := by
  refine frame_append ?_ ?_
  · exact frame_mono (Circ.decoder_frame Lc lc ec) fun w h => by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · exact frame_mono (dfsLinMap_frame _ _ _ _) fun w h => by
      rcases h with ⟨j, rfl⟩ | ⟨r, rfl⟩ | rfl
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

lemma extRead_frame [Fintype ι] [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    Circ.Frame (extRead g lc ec W acc dst f)
      (fun w => (∃ p, g p = w) ∨ (∃ i, lc i = w) ∨ (∃ c, ec c = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, dst k = w)) := by
  have hfwd : Circ.Frame (extReadFwd g lc ec W acc f)
      (fun w => (∃ p, g p = w) ∨ (∃ i, lc i = w) ∨ (∃ c, ec c = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, dst k = w)) :=
    frame_mono (extReadFwd_frame g lc ec W acc f) fun _ h => by tauto
  have hctrl : Circ.Frame (ctrlXor ec W dst)
      (fun w => (∃ p, g p = w) ∨ (∃ i, lc i = w) ∨ (∃ c, ec c = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, dst k = w)) := by
    intro x hx w hw'
    simp only [ctrlXor, ctrlXorTriples, List.mem_map, List.mem_flatMap, List.mem_finRange,
      true_and] at hx
    obtain ⟨_, ⟨c, -, k, rfl⟩, rfl⟩ := hx
    simp only [Circ.tofOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(c, k), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))))
  exact frame_append (frame_append hfwd hctrl) (frame_reverse hfwd)

/-- This result holds under the hypotheses of `Graded.Prop21.listFn_extRead`. **Semantics of `extRead`:** when `g` holds one-hot indicators of `(r₀, a₀)` and
`ec, W, acc` are clean, `extRead` XORs `f r₀ (z ∘ lc) a₀` into `dst` and leaves every other
wire unchanged. -/
theorem listFn_extRead [Fintype ι] [DecidableEq ι]
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lc : Fin Lc → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin K → ι} {acc : ι} {dst : Fin K → ι}
    (hw : ExtReadWires g lc ec W acc dst)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K))
    (r₀ : Bits (Fin Lr)) (a₀ : Bits (Fin Lin)) (z : Bits ι)
    (hg : ∀ r a, z (g (r, a)) = decide (r = r₀ ∧ a = a₀))
    (hec0 : ∀ c, z (ec c) = false) (hW0 : ∀ q, z (W q) = false) (hacc0 : z acc = false) :
    (∀ k, Circ.listFn (extRead g lc ec W acc dst f) z (dst k) =
      xor (z (dst k)) (f r₀ (z ∘ lc) a₀ k)) ∧
    (∀ v, (∀ k, dst k ≠ v) → Circ.listFn (extRead g lc ec W acc dst f) z v = z v) := by
  -- Step 1: decoder lc -> ec
  obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder Lc lc ec hw.hec hw.hlc_ec z hec0
  set z1 := Circ.listFn (Circ.decoder Lc lc ec) z with hz1
  have hz1_g : ∀ p, z1 (g p) = z (g p) := fun p => hd2 (g p) (fun c h => hw.hg_ec p c h.symm)
  have hz1_W : ∀ q, z1 (W q) = false := fun q => by
    rw [hd2 (W q) (fun c h => hw.hec_W c q h), hW0 q]
  have hz1_acc : z1 acc = false := by
    rw [hd2 acc (fun c h => hw.hec_acc c h), hacc0]
  -- Step 2: dfsLinMap (g ∘ eIn) (W ∘ eOut) acc (extMat f)
  have hWinj : Function.Injective (W ∘ eOut Lc K) := hw.hW.comp (eOut Lc K).injective
  obtain ⟨hl1, hl2⟩ := listFn_dfsLinMap (x := g ∘ eIn Lr Lin) (extMat f) hWinj
    (fun j r => hw.hg_W _ _) (fun j => hw.hg_acc _) (fun r => hw.hW_acc _) z1 hz1_acc
  set z2 := Circ.listFn (extReadFwd g lc ec W acc f) z with hz2
  have hz2_eq : z2 = Circ.listFn (dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)) z1 := by
    simp only [hz2, extReadFwd, Circ.listFn_append, Function.comp_apply, hz1]
  have hz2_ec : ∀ c, z2 (ec c) = decide (z ∘ lc = c) := fun c => by
    rw [hz2_eq, hl2 (ec c) (fun r h => hw.hec_W c _ h.symm), hd1 c]
  have hz2_W : ∀ c k, z2 (W (c, k)) = f r₀ c a₀ k := fun c k => by
    have hidx : (W ∘ eOut Lc K) ((eOut Lc K).symm (c, k)) = W (c, k) := by simp
    rw [hz2_eq, ← hidx, hl1, hidx, hz1_W, Bool.false_xor]
    have hsum : (∑ j : Fin (2 ^ Lr * 2 ^ Lin),
        extMat f ((eOut Lc K).symm (c, k)) j * bv (z1 (g (eIn Lr Lin j)))) =
        bv (f r₀ c a₀ k) := by
      have heq : (fun j : Fin (2 ^ Lr * 2 ^ Lin) =>
          extMat f ((eOut Lc K).symm (c, k)) j * bv (z1 (g (eIn Lr Lin j)))) =
          fun j => bv (f (eIn Lr Lin j).1 c (eIn Lr Lin j).2 k) *
            bv (z (g (eIn Lr Lin j))) := by
        funext j
        simp only [extMat, Matrix.of_apply, Equiv.apply_symm_apply, hz1_g]
      rw [heq, (eIn Lr Lin).sum_comp (fun p : Bits (Fin Lr) × Bits (Fin Lin) =>
        bv (f p.1 c p.2 k) * bv (z (g p)))]
      rw [Finset.sum_eq_single (r₀, a₀)]
      · simp [hg r₀ a₀]
      · intro p _ hp
        have hfalse : z (g p) = false := by
          rcases p with ⟨r, a⟩
          rw [hg r a, decide_eq_false]
          rintro ⟨rfl, rfl⟩
          exact hp rfl
        simp [hfalse]
      · simp
    simp only [Function.comp_apply]
    rw [hsum]
    cases f r₀ c a₀ k <;> decide
  have hz2_dst : ∀ k, z2 (dst k) = z (dst k) := fun k => by
    rw [hz2_eq, hl2 (dst k) (fun r h => hw.hW_dst _ k h),
      hd2 (dst k) (fun c h => hw.hec_dst c k h)]
  -- Step 3: ctrlXor ec W dst
  have hctrl : ∀ t ∈ ctrlXorTriples ec W dst, ∀ t' ∈ ctrlXorTriples ec W dst,
      t.1 ≠ t'.2.2 ∧ t.2.1 ≠ t'.2.2 := by
    intro t ht t' ht'
    simp only [ctrlXorTriples, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at ht ht'
    obtain ⟨c, -, k, rfl⟩ := ht
    obtain ⟨c', -, k', rfl⟩ := ht'
    exact ⟨hw.hec_dst c k', hw.hW_dst (c, k) k'⟩
  set z3 := Circ.listFn (ctrlXor ec W dst) z2 with hz3
  have hz3_dst : ∀ k, z3 (dst k) = xor (z (dst k)) (f r₀ (z ∘ lc) a₀ k) := fun k => by
    rw [hz3, ctrlXor, Circ.listFn_xorLayer _ hctrl, hz2_dst k]
    congr 1
    apply bv_inj
    rw [bv_xorVal_prop]
    simp only [ctrlXorTriples, List.map_flatMap, List.map_map, Function.comp_def]
    rw [sum_flatMap_eq]
    have hinner : ∀ c : Bits (Fin Lc),
        ((List.finRange K).map fun k' =>
          if dst k' = dst k then bv (z2 (ec c)) * bv (z2 (W (c, k'))) else 0).sum =
        bv (z2 (ec c)) * bv (z2 (W (c, k))) := by
      intro c
      rw [← Fin.sum_univ_def]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        rw [if_neg (fun h => hk' (hw.hdst h))]
      · simp
    simp only [hinner]
    rw [sum_allBits_list]
    rw [Finset.sum_eq_single (z ∘ lc)]
    · simp only [hz2_ec, decide_true, bv_true, one_mul, hz2_W]; rfl
    · intro c _ hc
      rw [hz2_ec c, decide_eq_false (Ne.symm hc), bv_false, zero_mul]
    · simp
  have hz3_other : ∀ v, (∀ k, dst k ≠ v) → z3 v = z2 v := fun v hv => by
    rw [hz3, ctrlXor, Circ.listFn_xorLayer _ hctrl, xorVal_eq_false_of_ne]
    · simp
    · intro t ht h
      simp only [ctrlXorTriples, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and] at ht
      obtain ⟨_, -, k, rfl⟩ := ht
      exact hv k h
  -- Step 4: reverse extReadFwd
  have hF := extReadFwd_frame g lc ec W acc f
  have hdst_out : ∀ k, ¬((∃ p, g p = dst k) ∨ (∃ i, lc i = dst k) ∨ (∃ c, ec c = dst k) ∨
      (∃ q, W q = dst k) ∨ dst k = acc) := by
    intro k
    rintro (⟨p, h⟩ | ⟨i, h⟩ | ⟨c, h⟩ | ⟨q, h⟩ | h)
    · exact hw.hg_dst p k h
    · exact hw.hlc_dst i k h
    · exact hw.hec_dst c k h
    · exact hw.hW_dst q k h
    · exact hw.hacc_dst k h.symm
  have hfull : Circ.listFn (extRead g lc ec W acc dst f) z =
      Circ.listFn (extReadFwd g lc ec W acc f).reverse z3 := by
    simp only [extRead, Circ.listFn_append, Function.comp_apply, ← hz2, ← hz3]
  rw [hfull]
  refine ⟨fun k => ?_, fun v hv => ?_⟩
  · rw [Circ.listFn_apply_of_frame hF.reverse z3 (dst k) (hdst_out k), hz3_dst k]
  · by_cases hFv : (∃ p, g p = v) ∨ (∃ i, lc i = v) ∨ (∃ c, ec c = v) ∨
        (∃ q, W q = v) ∨ v = acc
    · rw [Circ.listFn_congr_of_frame hF.reverse z3 z2
        (fun w hFw => hz3_other w (fun k h => hdst_out k (h ▸ hFw))) v hFv,
        hz2, Circ.listFn_reverse_apply]
    · rw [Circ.listFn_apply_of_frame hF.reverse z3 v hFv, hz3_other v hv, hz2,
        Circ.listFn_apply_of_frame hF z v hFv]

lemma length_ctrlXor (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (dst : Fin K → ι) :
    (ctrlXor ec W dst).length = 2 ^ Lc * K := by
  simp only [ctrlXor, ctrlXorTriples, List.length_map, List.length_flatMap, List.length_finRange,
    List.map_const', List.sum_replicate, length_allBits, smul_eq_mul]

lemma tof_ctrlXor (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (dst : Fin K → ι) :
    ((ctrlXor ec W dst).map Gate.tof).sum = 2 ^ Lc * K := by
  have hmap : (ctrlXor ec W dst).map Gate.tof = (ctrlXor ec W dst).map fun _ => 1 := by
    apply List.map_congr_left
    intro x hx
    simp only [ctrlXor, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  rw [hmap, List.map_const', List.sum_replicate, length_ctrlXor, smul_eq_mul, mul_one]

/-- **Toffoli count bound for `extRead`.** -/
theorem tof_extRead_le (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ((extRead g lc ec W acc dst f).map Gate.tof).sum ≤ 2 ^ Lc * K + 2 * 2 ^ Lc := by
  have hfwd : ((extReadFwd g lc ec W acc f).map Gate.tof).sum = 2 ^ Lc - 1 := by
    simp only [extReadFwd, List.map_append, List.sum_append, tof_decoder, tof_dfsLinMap, add_zero]
  simp only [extRead, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    hfwd, tof_ctrlXor]
  omega

/-- Trivial gate count bound for `extRead` when `K = 0`. -/
lemma length_extRead_zero_le (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin 0 → ι) (acc : ι) (dst : Fin 0 → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin 0)) :
    (extRead g lc ec W acc dst f).length ≤ 8 * 2 ^ Lc := by
  have hlin : (dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc 0) acc (extMat f)).length = 0 := by
    simp [dfsLinMap]
  simp only [extRead, extReadFwd, List.length_append, List.length_reverse, length_decoder,
    hlin, length_ctrlXor, mul_zero, add_zero]
  omega

/-- **Total gate count bound for `extRead`**, valid for all `Lr Lc Lin K : ℕ`. -/
theorem length_extRead_le (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lc : Fin Lc → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin K → ι) (acc : ι) (dst : Fin K → ι)
    (f : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Bits (Fin K)) :
    ((extRead g lc ec W acc dst f).length : ℝ) ≤
      48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
        ((2 : ℝ) ^ Lin * (K : ℝ)) + (2 : ℝ) ^ Lc * (K : ℝ)) +
      10 * (2 : ℝ) ^ Lc * ((K : ℝ) + 1) := by
  have hlogc_pos : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Lc) :=
    Real.logb_pos (by norm_num) (by linarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc])
  have hdec : (Circ.decoder Lc lc ec).length ≤ 2 * 2 ^ Lc := by
    rw [length_decoder]; omega
  have hexact : (extRead g lc ec W acc dst f).length =
      2 * (Circ.decoder Lc lc ec).length +
      2 * (dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)).length +
      2 ^ Lc * K := by
    simp only [extRead, extReadFwd, List.length_append, List.length_reverse, length_ctrlXor]
    omega
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h0 : (extRead g lc ec W acc dst f).length ≤ 8 * 2 ^ Lc :=
      length_extRead_zero_le g lc ec W acc dst f
    have h0R : ((extRead g lc ec W acc dst f).length : ℝ) ≤ 8 * (2 : ℝ) ^ Lc := by
      exact_mod_cast h0
    simp only [Nat.cast_zero, mul_zero, zero_add, add_zero]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) Lc]
  · have hlin := length_dfsLinMap_le (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)
    have hlog_mono : Real.logb 2 (2 + (2 : ℝ) ^ Lc) ≤
        Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      have hK1 : 1 ≤ K := hK
      have hle : 2 ^ Lc ≤ 2 ^ Lc * K := Nat.le_mul_of_pos_right _ hK1
      have hleR : (2 : ℝ) ^ Lc ≤ ((2 ^ Lc * K : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    have hdiv :
        (((2 ^ Lr * 2 ^ Lin : ℕ) : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ)) /
          Real.logb 2 (2 + ((2 ^ Lc * K : ℕ) : ℝ)) ≤
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc)) *
          ((2 : ℝ) ^ Lin * (K : ℝ)) := by
      have hnum : (((2 ^ Lr * 2 ^ Lin : ℕ) : ℝ) * ((2 ^ Lc * K : ℕ) : ℝ)) =
          ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) * ((2 : ℝ) ^ Lin * (K : ℝ)) := by
        push_cast; ring
      rw [hnum, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hlogc_pos hlog_mono
    have hlin' :
        ((dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)).length : ℝ) ≤
        24 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
          ((2 : ℝ) ^ Lin * (K : ℝ)) + (2 : ℝ) ^ Lc * (K : ℝ)) := by
      have hbcast : ((2 ^ Lc * K : ℕ) : ℝ) = (2 : ℝ) ^ Lc * (K : ℝ) := by push_cast; rfl
      rw [hbcast] at hlin hdiv
      linarith
    have hdecR : ((Circ.decoder Lc lc ec).length : ℝ) ≤ 2 * (2 : ℝ) ^ Lc := by
      exact_mod_cast hdec
    have hexactR : ((extRead g lc ec W acc dst f).length : ℝ) =
        2 * ((Circ.decoder Lc lc ec).length : ℝ) +
        2 * ((dfsLinMap (g ∘ eIn Lr Lin) (W ∘ eOut Lc K) acc (extMat f)).length : ℝ) +
        (2 : ℝ) ^ Lc * (K : ℝ) := by
      exact_mod_cast hexact
    have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ Lc := by positivity
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith

end ExtRead

/-! ### Local legalization helper for small gate lists -/

section LegalList

variable {ι : Type*} [DecidableEq ι]

/-- Local legalization of a gate list (used ONLY on the `m + 1` gates of `Circ.wordApply`). -/
def legalList (gs : List (Gate ι)) : List (Gate ι) := gs.flatMap Gate.legal

lemma listOp_legalList [Fintype ι] (gs : List (Gate ι)) :
    Circ.listOp (legalList gs) = Circ.listOp gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [legalList, List.flatMap_cons, Circ.listOp_append, Circ.listOp, ← legalList, ih,
      Gate.listOp_legal]

lemma legalList_elem {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.NoT) :
    ∀ g' ∈ legalList gs, g'.Elem := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact Gate.elem_of_mem_legal (h g hg) hg'

lemma length_legalList_le (gs : List (Gate ι)) : (legalList gs).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [legalList]
  | cons g gs ih =>
    simp only [legalList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := Gate.length_legal_le g
    omega

lemma tof_legalList_le (gs : List (Gate ι)) :
    ((legalList gs).map Gate.tof).sum ≤ (gs.map Gate.tof).sum := by
  induction gs with
  | nil => simp [legalList]
  | cons g gs ih =>
    simp only [legalList, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Gate.tof_legal_le g) ih

lemma frame_legalList {gs : List (Gate ι)} {U : ι → Prop} (h : Circ.Frame gs U) :
    Circ.Frame (legalList gs) U := by
  intro g' hg' w hw
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  apply h g hg w
  cases g with
  | cz a b =>
    simp only [Gate.legal] at hg'
    split_ifs at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'
      simp only [Gate.wires, List.mem_singleton] at hw
      simp [Gate.wires, hw]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;>
        simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
        simp [Gate.wires, hw]
  | cnot c t =>
    simp only [Gate.legal] at hg'
    split_ifs at hg'
    · simp at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'; exact hw
  | toffoli c₁ c₂ t =>
    simp only [Gate.legal] at hg'
    split_ifs at hg'
    · simp at hg'
    · simp only [List.mem_singleton] at hg'; subst hg'
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp [Gate.wires]
    · simp only [List.mem_singleton] at hg'; subst hg'; exact hw
  | _ =>
    simp only [Gate.legal, List.mem_singleton] at hg'; subst hg'; exact hw

end LegalList

/-! ### Bridge to `Circ.wordCorr` (`Semantics/PhaseFeed.lean`) -/

section WordCorrBridge

variable {ι : Type*} {Lr Lc Lin m : ℕ}

/-- Row part of a split label `Bits (Fin (Lr + Lc + Lin))`. -/
def labR (x : Bits (Fin (Lr + Lc + Lin))) : Bits (Fin Lr) :=
  fun i => x (Fin.castAdd Lin (Fin.castAdd Lc i))

/-- Column part of a split label `Bits (Fin (Lr + Lc + Lin))`. -/
def labC (x : Bits (Fin (Lr + Lc + Lin))) : Bits (Fin Lc) :=
  fun j => x (Fin.castAdd Lin (Fin.natAdd Lr j))

/-- Internal part of a split label `Bits (Fin (Lr + Lc + Lin))`. -/
def labIn (x : Bits (Fin (Lr + Lc + Lin))) : Bits (Fin Lin) :=
  fun k => x (Fin.natAdd (Lr + Lc) k)

/-- Join `(r, c, a)` into `Bits (Fin (Lr + Lc + Lin))`. -/
def joinRCI (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (a : Bits (Fin Lin)) :
    Bits (Fin (Lr + Lc + Lin)) :=
  Fin.append (Fin.append r c) a

lemma joinRCI_lab (x : Bits (Fin (Lr + Lc + Lin))) :
    joinRCI (labR x) (labC x) (labIn x) = x := by
  funext i
  refine Fin.addCases (fun i1 => ?_) (fun i2 => ?_) i
  · refine Fin.addCases (fun ir => ?_) (fun ic => ?_) i1
    · simp [joinRCI, labR]
    · simp [joinRCI, labC]
  · simp [joinRCI, labIn]

/-- Column sub-register of `lab : Fin (Lr + Lc + Lin) → ι`. -/
def labColReg (lab : Fin (Lr + Lc + Lin) → ι) : Fin Lc → ι :=
  fun j => lab (Fin.castAdd Lin (Fin.natAdd Lr j))

/-- Pack `(c₀, c)` into a `Fin (m + 1)` destination register (`0 ↦ c₀`, `k.succ ↦ c k`). -/
def wordDst (c : Fin m → ι) (c₀ : ι) : Fin (m + 1) → ι := Fin.cons c₀ c

/-- Correction-word table of width `m + 1` for outcome `s`: bit `0` is `corrBit`, bits `k+1` are
`corrMask`. -/
def extCorrTable (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) (r : Bits (Fin Lr)) (col : Bits (Fin Lc)) (a : Bits (Fin Lin)) :
    Bits (Fin (m + 1)) :=
  Fin.cons (Circ.corrBit Q s (joinRCI r col a)) (Circ.corrMask Q s (joinRCI r col a))

/-- Classical word loader using `extRead` for outcome `s`. -/
def extCorrLoad (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) : List (Gate ι) :=
  extRead g (labColReg lab) ec W acc (wordDst c c₀) (extCorrTable Q s)

/-- **Elementary external-grid correction** for outcome `s`: loads the correction word with
`extRead`, applies the locally legalized `Circ.wordApply c c₀ o`, and unloads with
`(extCorrLoad ...).reverse`. -/
def extCorr [DecidableEq ι] (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (lab : Fin (Lr + Lc + Lin) → ι) (ec : Bits (Fin Lc) → ι)
    (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι) (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) : List (Gate ι) :=
  extCorrLoad g lab ec W acc c c₀ Q s ++
    legalList (Circ.wordApply c c₀ o) ++
    (extCorrLoad g lab ec W acc c c₀ Q s).reverse

/-- Input support condition for `extCorr`: one-hot indicators `g`, clean `ec, W, acc, c, c₀`. -/
def GoodExt (lab : Fin (Lr + Lc + Lin) → ι) (g : Bits (Fin Lr) × Bits (Fin Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι) (z : Bits ι) : Prop :=
  (∀ r a, z (g (r, a)) = decide (labR (z ∘ lab) = r ∧ labIn (z ∘ lab) = a)) ∧
  (∀ col, z (ec col) = false) ∧
  (∀ q, z (W q) = false) ∧
  z acc = false ∧
  (∀ k, z (c k) = false) ∧
  z c₀ = false

lemma wordApply_noT (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    ∀ g ∈ Circ.wordApply c c₀ o, g.NoT := by
  intro g hg
  simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨_, _, rfl⟩ | rfl <;> trivial

lemma wordApply_tof_zero (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι) :
    ((Circ.wordApply c c₀ o).map Gate.tof).sum = 0 := by
  apply tof_sum_eq_zero
  intro g hg
  simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨_, _, rfl⟩ | rfl <;> rfl

lemma extCorr_elem [DecidableEq ι]
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin (m + 1) → ι} {acc : ι}
    {c : Fin m → ι} {c₀ : ι} (o : Fin m → ι)
    (hw : ExtReadWires g (labColReg lab) ec W acc (wordDst c c₀))
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) :
    ∀ x ∈ extCorr g lab ec W acc c c₀ o Q s, x.Elem := by
  intro x hx
  simp only [extCorr, List.mem_append, List.mem_reverse] at hx
  rcases hx with (hx | hx) | hx
  · exact extRead_elem hw _ x hx
  · exact legalList_elem (wordApply_noT c c₀ o) x hx
  · exact extRead_elem hw _ x hx

lemma extCorr_frame [Fintype ι] [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) :
    Circ.Frame (extCorr g lab ec W acc c c₀ o Q s)
      (fun w => (∃ p, g p = w) ∨ (∃ j, labColReg lab j = w) ∨ (∃ col, ec col = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, c k = w) ∨ w = c₀ ∨ (∃ k, o k = w)) := by
  have hld : Circ.Frame (extCorrLoad g lab ec W acc c c₀ Q s)
      (fun w => (∃ p, g p = w) ∨ (∃ j, labColReg lab j = w) ∨ (∃ col, ec col = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, c k = w) ∨ w = c₀ ∨ (∃ k, o k = w)) :=
    frame_mono (extRead_frame _ _ _ _ _ _ _) fun w h => by
      rcases h with h | h | h | h | h | ⟨k, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Fin.cases ?_ (fun k' => ?_) k
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', rfl⟩)))))
  have hwa : Circ.Frame (Circ.wordApply c c₀ o)
      (fun w => (∃ p, g p = w) ∨ (∃ j, labColReg lab j = w) ∨ (∃ col, ec col = w) ∨
        (∃ q, W q = w) ∨ w = acc ∨ (∃ k, c k = w) ∨ w = c₀ ∨ (∃ k, o k = w)) := by
    intro x hx w hw'
    simp only [Circ.wordApply, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨k, _, rfl⟩ | rfl
    · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))))))
    · simp only [Gate.wires, List.mem_singleton] at hw'; subst hw'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  exact frame_append (frame_append hld (frame_legalList hwa)) (frame_reverse hld)

/-- **Bridge to `Circ.wordCorr` / `wordCorr_valid`:** `extCorr` is a valid correction for `Q`
on `GoodExt`. -/
theorem extRead_corrValid [Fintype ι] [DecidableEq ι]
    {g : Bits (Fin Lr) × Bits (Fin Lin) → ι} {lab : Fin (Lr + Lc + Lin) → ι}
    {ec : Bits (Fin Lc) → ι} {W : Bits (Fin Lc) × Fin (m + 1) → ι} {acc : ι}
    {c : Fin m → ι} {c₀ : ι} {o : Fin m → ι}
    (hw : ExtReadWires g (labColReg lab) ec W acc (wordDst c c₀))
    (hco : ∀ i j, c i ≠ o j) (hc0o : ∀ j, c₀ ≠ o j)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    CorrValid (extCorr g lab ec W acc c c₀ o Q) lab o Q (GoodExt lab g ec W acc c c₀) := by
  have hvalid : CorrValid (Circ.wordCorr (extCorrLoad g lab ec W acc c c₀ Q) c c₀ o) lab o Q
      (GoodExt lab g ec W acc c c₀) := by
    apply wordCorr_valid (fun s => extRead_classical _ _ _ _ _ _ _)
    intro s z ⟨hg, hec0, hW0, hacc0, hc0, hc00⟩
    have hg' : ∀ r a, z (g (r, a)) = decide (r = labR (z ∘ lab) ∧ a = labIn (z ∘ lab)) := by
      intro r a
      rw [hg r a]
      congr 1
      exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    obtain ⟨h1, h2⟩ := listFn_extRead hw (extCorrTable Q s) (labR (z ∘ lab)) (labIn (z ∘ lab))
      z hg' hec0 hW0 hacc0
    have hjoin : joinRCI (labR (z ∘ lab)) (z ∘ labColReg lab) (labIn (z ∘ lab)) = z ∘ lab :=
      joinRCI_lab (z ∘ lab)
    refine ⟨?_, ?_, ?_⟩
    · funext k
      have hk := h1 k.succ
      simp only [wordDst, Fin.cons_succ, hc0 k, Bool.false_xor, extCorrTable, hjoin] at hk
      exact hk
    · have h0 := h1 0
      simp only [wordDst, Fin.cons_zero, hc00, Bool.false_xor, extCorrTable, hjoin] at h0
      exact h0
    · funext j
      apply h2 (o j)
      intro k
      refine Fin.cases (hc0o j) (fun i => hco i j) k
  intro s
  obtain ⟨θ, hθ, hθG⟩ := hvalid s
  refine ⟨θ, ?_, hθG⟩
  rw [← hθ]
  simp only [extCorr, Circ.wordCorr, Circ.listOp_append, listOp_legalList]

/-- **Toffoli count bound for `extCorr`.** -/
theorem tof_extCorr_le [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) :
    ((extCorr g lab ec W acc c c₀ o Q s).map Gate.tof).sum ≤
      2 * (2 ^ Lc * (m + 1) + 2 * 2 ^ Lc) := by
  have hwa : ((legalList (Circ.wordApply c c₀ o)).map Gate.tof).sum = 0 := by
    have := tof_legalList_le (Circ.wordApply c c₀ o)
    rw [wordApply_tof_zero] at this
    omega
  have hld := tof_extRead_le g (labColReg lab) ec W acc (wordDst c c₀) (extCorrTable Q s)
  simp only [extCorr, extCorrLoad, List.map_append, List.sum_append, List.map_reverse,
    List.sum_reverse, hwa, add_zero]
  omega

/-- **Total gate count bound for `extCorr`.** -/
theorem length_extCorr_le [DecidableEq ι]
    (g : Bits (Fin Lr) × Bits (Fin Lin) → ι) (lab : Fin (Lr + Lc + Lin) → ι)
    (ec : Bits (Fin Lc) → ι) (W : Bits (Fin Lc) × Fin (m + 1) → ι) (acc : ι)
    (c : Fin m → ι) (c₀ : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lr + Lc + Lin)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (s : Bits (Fin m)) :
    ((extCorr g lab ec W acc c c₀ o Q s).length : ℝ) ≤
      2 * (48 * (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) *
        ((2 : ℝ) ^ Lin * ((m + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ Lc * ((m + 1 : ℕ) : ℝ)) +
        10 * (2 : ℝ) ^ Lc * (((m + 1 : ℕ) : ℝ) + 1)) +
      3 * ((m + 1 : ℕ) : ℝ) := by
  have hwa : (legalList (Circ.wordApply c c₀ o)).length ≤ 3 * (m + 1) := by
    have h1 := length_legalList_le (Circ.wordApply c c₀ o)
    rw [length_wordApply] at h1
    exact h1
  have hlen : (extCorr g lab ec W acc c c₀ o Q s).length =
      2 * (extCorrLoad g lab ec W acc c c₀ Q s).length +
        (legalList (Circ.wordApply c c₀ o)).length := by
    simp only [extCorr, List.length_append, List.length_reverse]
    omega
  have hld := length_extRead_le g (labColReg lab) ec W acc (wordDst c c₀) (extCorrTable Q s)
  have hwaR : ((legalList (Circ.wordApply c c₀ o)).length : ℝ) ≤ 3 * ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hwa
  have hlenR : ((extCorr g lab ec W acc c c₀ o Q s).length : ℝ) =
      2 * ((extCorrLoad g lab ec W acc c c₀ Q s).length : ℝ) +
        ((legalList (Circ.wordApply c c₀ o)).length : ℝ) := by
    exact_mod_cast hlen
  unfold extCorrLoad at hlenR
  linarith

end WordCorrBridge

end Graded.Prop21
