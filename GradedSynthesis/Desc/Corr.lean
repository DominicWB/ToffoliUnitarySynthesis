import GradedSynthesis.Desc.Lang
import GradedSynthesis.Semantics.SplitLoad
import GradedSynthesis.Semantics.BilinLoad
import GradedSynthesis.Semantics.Module

/-!
# The correction rules are binary linear and bilinear functions of the record

Every measurement of the construction belongs to a teleportation (`Circ.teleport`), and there are
four correction rules:

* `Circ.selCorr` (a module selected by one-hot indicators, Section 6.2),
* `Circ.selCorrS` (the same with split loads, used by the construction with a cubic amplification
  step, docs/CUBIC_CONSTRUCTION.md),
* `Circ.modCorr` (a fixed module, Section 6.2 and Eq. (162)),
* `Circ.bselCorr` (a module bilinear in fed indicators, at the large leaf of that construction).

For each of them this file gives a list of conditional gates (`cselCorr`, `cselCorrS`,
`cmodCorr`, `cbselCorr`) whose conditions are binary polynomials of degree at most two in the
record `(u, v)` of the teleportation — rows `(M u)_k` of the stored binary matrices, their
quadratic forms `uᵀ Q u`, and single record bits — such that the gates selected on every record
are exactly the correction of the construction (`selG_cselCorr`, …), together with the size of
the rule (`csize_cselCorr`, …: polynomial in the register size and in the number of indicator
wires).

As a consequence every teleportation gadget of the construction is the semantics of a
description of polynomial size (`Describes.teleport_selCorr`, …).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

/-! ### Lengths of the basic gate lists (description sizes) -/

section Lengths

variable {ι : Type*}

lemma Circ.length_parityLoad_le {L : ℕ} (e : Bits (Fin L) → ι) (f : Bits (Fin L) → Bool) (t : ι) :
    (Circ.parityLoad e f t).length ≤ 2 ^ L := by
  unfold Circ.parityLoad
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (length_allBits L).le

lemma Circ.length_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    (Circ.decoder k x e).length = 2 ^ (k + 1) - 1
  | 0, _, _ => rfl
  | k + 1, x, e => by
    simp only [Circ.decoder, List.length_append, Circ.length_decoder k, List.length_flatMap,
      List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_allBits]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simp only [smul_eq_mul]
    rw [pow_succ 2 (k + 1)]
    omega

lemma Gate.length_ctrl_le (c q : ι) (g : Gate ι) : (g.ctrl c q).length ≤ 11 := by
  cases g <;> simp [Gate.ctrl]

end Lengths


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m L Lz Lh : ℕ} {R : Type*}

/-! ### Conditional loads -/

/-- The CNOTs `e x → t` under the conditions `F x`. -/
def cParityLoad (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι) : List (CGate ι R) :=
  (allBits L).map fun x => (F x, Gate.cnot (e x) t)

lemma selG_cParityLoad (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι) (r : Bits R) :
    selG (cParityLoad e F t) r = Circ.parityLoad e (fun x => (F x).eval r) t := by
  rw [cParityLoad, selG_map_cond]
  rfl

lemma csize_cParityLoad (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι) {B : ℕ}
    (hF : ∀ x, (F x).size ≤ B) : csize (cParityLoad e F t) ≤ 2 ^ L * (1 + B) := by
  have := csize_map_le (allBits L) F (fun x => Gate.cnot (e x) t) (B := B) fun x _ => hF x
  rwa [length_allBits] at this

/-- A conditional load–body–unload block. -/
def cLoadBlock (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι)
    (mid : List (CGate ι R)) : List (CGate ι R) :=
  cParityLoad e F t ++ mid ++ (cParityLoad e F t).reverse

lemma selG_cLoadBlock (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι)
    (mid : List (CGate ι R)) (r : Bits R) :
    selG (cLoadBlock e F t mid) r = Circ.loadBlock e (fun x => (F x).eval r) t (selG mid r) := by
  simp only [cLoadBlock, selG_append, selG_reverse, selG_cParityLoad, Circ.loadBlock]

lemma csize_cLoadBlock (e : Bits (Fin L) → ι) (F : Bits (Fin L) → Form R) (t : ι)
    (mid : List (CGate ι R)) {B : ℕ} (hF : ∀ x, (F x).size ≤ B) :
    csize (cLoadBlock e F t mid) ≤ 2 * (2 ^ L * (1 + B)) + csize mid := by
  simp only [cLoadBlock, csize_append, csize_reverse]
  have := csize_cParityLoad e F t hF
  omega

/-- `X^u` on a register, conditioned on the record bits `u`. -/
def cxRegU (o : Fin m → ι) : List (CGate ι (Fin m ⊕ Fin m)) :=
  (List.finRange m).map fun i => (uBit i, Gate.x (o i))

/-- `Z^v` on a register, conditioned on the record bits `v`. -/
def czRegV (o : Fin m → ι) : List (CGate ι (Fin m ⊕ Fin m)) :=
  (List.finRange m).map fun i => (vBit i, Gate.z (o i))

lemma selG_cxRegU (o : Fin m → ι) (u v : Bits (Fin m)) :
    selG (cxRegU o) (teleRec u v) = Circ.xReg o u := by
  rw [cxRegU, selG_map_cond]
  simp only [eval_uBit]
  rfl

lemma selG_czRegV (o : Fin m → ι) (u v : Bits (Fin m)) :
    selG (czRegV o) (teleRec u v) = Circ.zReg o v := by
  rw [czRegV, selG_map_cond]
  simp only [eval_vBit]
  rfl

lemma csize_cxRegU (o : Fin m → ι) : csize (cxRegU o) ≤ 3 * m := by
  have := csize_map_le (List.finRange m) (fun i => uBit i) (fun i => Gate.x (o i)) (B := 2)
    fun i _ => by simp [uBit]
  simp only [List.length_finRange] at this
  unfold cxRegU; omega

lemma csize_czRegV (o : Fin m → ι) : csize (czRegV o) ≤ 3 * m := by
  have := csize_map_le (List.finRange m) (fun i => vBit i) (fun i => Gate.z (o i)) (B := 2)
    fun i _ => by simp [vBit]
  simp only [List.length_finRange] at this
  unfold czRegV; omega

/-! ### The correction of a module selected by one-hot indicators -/

/-- **The correction rule of `Circ.selCorr`.** -/
def cselCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) : List (CGate ι (Fin m ⊕ Fin m)) :=
  ((List.finRange m).flatMap fun k =>
      cLoadBlock e (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])) ++
    cxRegU o ++ czRegV o ++ cLoadBlock e (fun x => uQuad (Q x)) t (alwaysL [Gate.z t])

theorem selG_cselCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    Circ.selCorr e t o Q u v = selG (cselCorr e t o Q) (teleRec u v) := by
  simp only [cselCorr, selG_append, selG_flatMap, selG_cLoadBlock, selG_alwaysL, selG_cxRegU,
    selG_czRegV, eval_uRow, eval_uQuad, Circ.selCorr]

lemma csize_cselCorr (e : Bits (Fin L) → ι) (t : ι) (o : Fin m → ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    csize (cselCorr e t o Q) ≤ 6 * (m + 1) ^ 2 * 2 ^ L := by
  have hrow : ∀ k, csize (cLoadBlock e (fun x => uRow (Q x + (Q x)ᵀ) k) t
      (alwaysL [Gate.cz t (o k)])) ≤ 2 * (2 ^ L * (2 + m)) + 2 := by
    intro k
    have := csize_cLoadBlock e (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])
      (B := 1 + m) fun x => size_uRow _ _
    simp only [csize_alwaysL, List.length_singleton] at this
    have e2 : 1 + (1 + m) = 2 + m := by ring
    rw [e2] at this
    omega
  have hq : csize (cLoadBlock e (fun x => uQuad (Q x)) t (alwaysL [Gate.z t])) ≤
      2 * (2 ^ L * (2 + m * m)) + 2 := by
    have := csize_cLoadBlock e (fun x => uQuad (Q x)) t (alwaysL [Gate.z t]) (B := 1 + m * m)
      fun x => size_uQuad _
    simp only [csize_alwaysL, List.length_singleton] at this
    have e2 : 1 + (1 + m * m) = 2 + m * m := by ring
    rw [e2] at this
    omega
  have hsum : csize ((List.finRange m).flatMap fun k =>
      cLoadBlock e (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])) ≤
      m * (2 * (2 ^ L * (2 + m)) + 2) := by
    rw [csize_flatMap]
    have := List.sum_le_card_nsmul ((List.finRange m).map fun k => csize
      (cLoadBlock e (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])))
      (2 * (2 ^ L * (2 + m)) + 2) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨k, -, rfl⟩ := hx
        exact hrow k)
    simpa using this
  have hx := csize_cxRegU (ι := ι) o
  have hz := csize_czRegV (ι := ι) o
  simp only [cselCorr, csize_append]
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have key : m * (2 * (2 ^ L * (2 + m)) + 2) + 3 * m + 3 * m + (2 * (2 ^ L * (2 + m * m)) + 2) ≤
      6 * (m + 1) ^ 2 * 2 ^ L := by
    have e1 : m * (2 * (2 ^ L * (2 + m)) + 2) + 3 * m + 3 * m + (2 * (2 ^ L * (2 + m * m)) + 2) =
        2 ^ L * (4 * m * m + 4 * m + 4) + 8 * m + 2 := by ring
    rw [e1]
    have h2 : 8 * m + 2 ≤ 2 ^ L * (8 * m + 2) := Nat.le_mul_of_pos_left _ h1
    nlinarith
  omega

/-! ### The correction of a module selected by a split label -/

/-- One low value of a conditional split load. -/
def csloadOne (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) (c : Bits (Fin Lz)) : List (CGate ι R) :=
  cParityLoad eh (fun a => F (Fin.append c a)) s ++ alwaysL [Gate.toffoli (ez c) s t] ++
    cParityLoad eh (fun a => F (Fin.append c a)) s

/-- The conditional split load. -/
def csload (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) : List (CGate ι R) :=
  (allBits Lz).flatMap (csloadOne ez eh s F t)

/-- A conditional split-load block. -/
def csloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) (mid : List (CGate ι R)) : List (CGate ι R) :=
  csload ez eh s F t ++ mid ++ (csload ez eh s F t).reverse

lemma selG_csload (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) (r : Bits R) :
    selG (csload ez eh s F t) r = Circ.sload ez eh s (fun x => (F x).eval r) t := by
  simp only [csload, csloadOne, selG_flatMap, selG_append, selG_cParityLoad, selG_alwaysL,
    Circ.sload]
  rfl

lemma selG_csloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) (mid : List (CGate ι R)) (r : Bits R) :
    selG (csloadBlock ez eh s F t mid) r =
      Circ.sloadBlock ez eh s (fun x => (F x).eval r) t (selG mid r) := by
  simp only [csloadBlock, selG_append, selG_reverse, selG_csload, Circ.sloadBlock]

lemma csize_csload (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) {B : ℕ} (hF : ∀ x, (F x).size ≤ B) :
    csize (csload ez eh s F t) ≤ 2 ^ Lz * (2 * (2 ^ Lh * (1 + B)) + 2) := by
  have hone : ∀ c, csize (csloadOne ez eh s F t c) ≤ 2 * (2 ^ Lh * (1 + B)) + 2 := by
    intro c
    have := csize_cParityLoad eh (fun a => F (Fin.append c a)) s (B := B) fun a => hF _
    simp only [csloadOne, csize_append, csize_alwaysL, List.length_singleton]
    omega
  rw [csload, csize_flatMap]
  have := List.sum_le_card_nsmul ((allBits Lz).map fun c => csize (csloadOne ez eh s F t c))
    (2 * (2 ^ Lh * (1 + B)) + 2) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact hone c)
  simpa [length_allBits] using this

lemma csize_csloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (F : Bits (Fin (Lz + Lh)) → Form R) (t : ι) (mid : List (CGate ι R)) {B : ℕ}
    (hF : ∀ x, (F x).size ≤ B) :
    csize (csloadBlock ez eh s F t mid) ≤
      2 * (2 ^ Lz * (2 * (2 ^ Lh * (1 + B)) + 2)) + csize mid := by
  simp only [csloadBlock, csize_append, csize_reverse]
  have := csize_csload ez eh s F t hF
  omega

/-- **The correction rule of `Circ.selCorrS`.** -/
def cselCorrS (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s t : ι) (o : Fin m → ι)
    (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    List (CGate ι (Fin m ⊕ Fin m)) :=
  ((List.finRange m).flatMap fun k =>
      csloadBlock ez eh s (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])) ++
    cxRegU o ++ czRegV o ++ csloadBlock ez eh s (fun x => uQuad (Q x)) t (alwaysL [Gate.z t])

theorem selG_cselCorrS (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s t : ι)
    (o : Fin m → ι) (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) :
    Circ.selCorrS ez eh s t o Q u v = selG (cselCorrS ez eh s t o Q) (teleRec u v) := by
  simp only [cselCorrS, selG_append, selG_flatMap, selG_csloadBlock, selG_alwaysL, selG_cxRegU,
    selG_czRegV, eval_uRow, eval_uQuad, Circ.selCorrS]

lemma csize_cselCorrS (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s t : ι)
    (o : Fin m → ι) (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    csize (cselCorrS ez eh s t o Q) ≤ 16 * (m + 1) ^ 3 * 2 ^ Lz * 2 ^ Lh := by
  set A := 2 ^ Lz with hA
  set H := 2 ^ Lh with hH
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hH1 : 1 ≤ H := Nat.one_le_two_pow
  have hrow : ∀ k, csize (csloadBlock ez eh s (fun x => uRow (Q x + (Q x)ᵀ) k) t
      (alwaysL [Gate.cz t (o k)])) ≤ 2 * (A * (2 * (H * (2 + m)) + 2)) + 2 := by
    intro k
    have := csize_csloadBlock ez eh s (fun x => uRow (Q x + (Q x)ᵀ) k) t
      (alwaysL [Gate.cz t (o k)]) (B := 1 + m) fun x => size_uRow _ _
    simp only [csize_alwaysL, List.length_singleton] at this
    have e2 : 1 + (1 + m) = 2 + m := by ring
    rw [e2] at this
    omega
  have hq : csize (csloadBlock ez eh s (fun x => uQuad (Q x)) t (alwaysL [Gate.z t])) ≤
      2 * (A * (2 * (H * (2 + m * m)) + 2)) + 2 := by
    have := csize_csloadBlock ez eh s (fun x => uQuad (Q x)) t (alwaysL [Gate.z t])
      (B := 1 + m * m) fun x => size_uQuad _
    simp only [csize_alwaysL, List.length_singleton] at this
    have e2 : 1 + (1 + m * m) = 2 + m * m := by ring
    rw [e2] at this
    omega
  have hsum : csize ((List.finRange m).flatMap fun k =>
      csloadBlock ez eh s (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])) ≤
      m * (2 * (A * (2 * (H * (2 + m)) + 2)) + 2) := by
    rw [csize_flatMap]
    have := List.sum_le_card_nsmul ((List.finRange m).map fun k => csize
      (csloadBlock ez eh s (fun x => uRow (Q x + (Q x)ᵀ) k) t (alwaysL [Gate.cz t (o k)])))
      (2 * (A * (2 * (H * (2 + m)) + 2)) + 2) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨k, -, rfl⟩ := hx
        exact hrow k)
    simpa using this
  have hx := csize_cxRegU (ι := ι) o
  have hz := csize_czRegV (ι := ι) o
  simp only [cselCorrS, csize_append]
  have hAH : 1 ≤ A * H := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have key : m * (2 * (A * (2 * (H * (2 + m)) + 2)) + 2) + 3 * m + 3 * m +
      (2 * (A * (2 * (H * (2 + m * m)) + 2)) + 2) ≤ 16 * (m + 1) ^ 3 * A * H := by
    have e1 : m * (2 * (A * (2 * (H * (2 + m)) + 2)) + 2) + 3 * m + 3 * m +
        (2 * (A * (2 * (H * (2 + m * m)) + 2)) + 2) =
        A * H * (4 * m * m + 8 * m + 4 * m * m + 8) + A * (4 * m + 4) + 8 * m + 2 := by ring
    rw [e1]
    have h2 : A * (4 * m + 4) ≤ A * H * (4 * m + 4) := by
      have : A ≤ A * H := Nat.le_mul_of_pos_right _ hH1
      exact Nat.mul_le_mul_right _ this
    have h3 : 8 * m + 2 ≤ A * H * (8 * m + 2) := Nat.le_mul_of_pos_left _ hAH
    have e3 : 16 * (m + 1) ^ 3 * A * H = A * H * (16 * (m + 1) ^ 3) := by ring
    rw [e3]
    have h4 : 8 * m * m + 8 * m + 8 + (4 * m + 4) + (8 * m + 2) ≤ 16 * (m + 1) ^ 3 := by
      have e4 : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
      rw [e4]
      nlinarith [Nat.zero_le (m * m * m)]
    calc A * H * (4 * m * m + 8 * m + 4 * m * m + 8) + A * (4 * m + 4) + 8 * m + 2
        ≤ A * H * (4 * m * m + 8 * m + 4 * m * m + 8) + A * H * (4 * m + 4) +
            A * H * (8 * m + 2) := by omega
      _ = A * H * (8 * m * m + 8 * m + 8 + (4 * m + 4) + (8 * m + 2)) := by ring
      _ ≤ A * H * (16 * (m + 1) ^ 3) := Nat.mul_le_mul_left _ h4
  omega

/-! ### The correction of a fixed module -/

/-- **The correction rule of `Circ.modCorr`.** -/
def cmodCorr (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (o : Fin m → ι) (w : ι) :
    List (CGate ι (Fin m ⊕ Fin m)) :=
  (List.finRange m).map (fun i => (uRow (Q + Qᵀ) i, Gate.z (o i))) ++ cxRegU o ++ czRegV o ++
    condL (uQuad Q) (negGadget w)

theorem selG_cmodCorr (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (o : Fin m → ι) (w : ι)
    (u v : Bits (Fin m)) :
    Circ.modCorr Q o w u v = selG (cmodCorr Q o w) (teleRec u v) := by
  simp only [cmodCorr, selG_append, selG_map_cond, selG_cxRegU, selG_czRegV, selG_condL,
    eval_uRow, eval_uQuad, Circ.modCorr, decide_eq_true_eq]
  rfl

lemma csize_cmodCorr (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (o : Fin m → ι) (w : ι) :
    csize (cmodCorr Q o w) ≤ 8 * (m + 1) ^ 3 := by
  have h1 := csize_map_le (List.finRange m) (fun i => uRow (Q + Qᵀ) i) (fun i => Gate.z (o i))
    (B := 1 + m) fun i _ => size_uRow _ _
  simp only [List.length_finRange] at h1
  have hx := csize_cxRegU (ι := ι) o
  have hz := csize_czRegV (ι := ι) o
  have hn : csize (condL (uQuad Q) (negGadget w) : List (CGate ι (Fin m ⊕ Fin m))) ≤
      4 * (2 + m * m) := by
    rw [csize_condL]
    have := size_uQuad Q
    simp only [negGadget, List.length_cons, List.length_nil]
    omega
  simp only [cmodCorr, csize_append]
  have e4 : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
  rw [e4]
  nlinarith [Nat.zero_le (m * m * m)]

/-! ### The correction of a module bilinear in fed indicators -/

section Bilin

variable {Cz Ch : Type*} [Fintype Cz] [Fintype Ch]

/-- CNOTs `g a → t` under the conditions `F a`. -/
noncomputable def cgLoad (g : Ch → ι) (F : Ch → Form R) (t : ι) : List (CGate ι R) :=
  (Finset.univ.toList : List Ch).map fun a => (F a, Gate.cnot (g a) t)

lemma selG_cgLoad (g : Ch → ι) (F : Ch → Form R) (t : ι) (r : Bits R) :
    selG (cgLoad g F t) r = Circ.gLoad g (fun a => (F a).eval r) t := by
  rw [cgLoad, selG_map_cond, Circ.gLoad, List.map_map]
  rfl

/-- The conditional computation part of one column block. -/
noncomputable def cbcomp (B : BWires ι Cz Ch) (F : Cz → Ch → Bool → Form R) (c : Cz) : List (CGate ι R) :=
  cgLoad B.g (fun a => F c a false) B.s ++
    cgLoad B.g (fun a => Form.add (F c a false) (F c a true)) B.s2 ++
    alwaysL [Gate.toffoli B.wa B.s2 B.s]

/-- One conditional column block. -/
noncomputable def cbload1 (B : BWires ι Cz Ch) (F : Cz → Ch → Bool → Form R) (c : Cz) : List (CGate ι R) :=
  cbcomp B F c ++ alwaysL [Gate.toffoli (B.zi c) B.s B.t] ++ (cbcomp B F c).reverse

/-- The conditional bilinear load. -/
noncomputable def cbload (B : BWires ι Cz Ch) (F : Cz → Ch → Bool → Form R) : List (CGate ι R) :=
  (Finset.univ.toList : List Cz).flatMap (cbload1 B F)

/-- A conditional load–diagonal–unload block. -/
def cbblock (Ld mid : List (CGate ι R)) : List (CGate ι R) := Ld ++ mid ++ Ld.reverse

lemma selG_cbload (B : BWires ι Cz Ch) (F : Cz → Ch → Bool → Form R) (r : Bits R) :
    selG (cbload B F) r = Circ.bload B (fun c a w => (F c a w).eval r) := by
  simp only [cbload, cbload1, cbcomp, selG_flatMap, selG_append, selG_reverse, selG_cgLoad,
    selG_alwaysL, Form.eval_add, Circ.bload]
  rfl

lemma selG_cbblock (Ld mid : List (CGate ι R)) (r : Bits R) :
    selG (cbblock Ld mid) r = Circ.bblock (selG Ld r) (selG mid r) := by
  simp only [cbblock, selG_append, selG_reverse, Circ.bblock]

lemma csize_cgLoad (g : Ch → ι) (F : Ch → Form R) (t : ι) {B : ℕ} (hF : ∀ a, (F a).size ≤ B) :
    csize (cgLoad g F t) ≤ Fintype.card Ch * (1 + B) := by
  have := csize_map_le (Finset.univ.toList : List Ch) F (fun a => Gate.cnot (g a) t) (B := B)
    fun a _ => hF a
  rwa [Finset.length_toList, Finset.card_univ] at this

lemma csize_cbload (B : BWires ι Cz Ch) (F : Cz → Ch → Bool → Form R) {K : ℕ}
    (hF : ∀ c a w, (F c a w).size ≤ K) :
    csize (cbload B F) ≤ Fintype.card Cz * (4 * (Fintype.card Ch * (1 + 2 * K)) + 6) := by
  have hone : ∀ c, csize (cbload1 B F c) ≤ 4 * (Fintype.card Ch * (1 + 2 * K)) + 6 := by
    intro c
    have h1 := csize_cgLoad B.g (fun a => F c a false) B.s (B := 2 * K) fun a => by
      have := hF c a false; omega
    have h2 := csize_cgLoad B.g (fun a => Form.add (F c a false) (F c a true)) B.s2 (B := 2 * K)
      fun a => (Form.size_add _ _).trans (by have := hF c a false; have := hF c a true; omega)
    simp only [cbload1, cbcomp, csize_append, csize_reverse, csize_alwaysL, List.length_singleton]
    omega
  rw [cbload, csize_flatMap]
  have := List.sum_le_card_nsmul ((Finset.univ.toList : List Cz).map fun c => csize (cbload1 B F c))
    (4 * (Fintype.card Ch * (1 + 2 * K)) + 6) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact hone c)
  simpa [Finset.length_toList] using this

/-- **The correction rule of `Circ.bselCorr`.** -/
noncomputable def cbselCorr (B : BWires ι Cz Ch) (o : Fin m → ι)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) : List (CGate ι (Fin m ⊕ Fin m)) :=
  ((List.finRange m).flatMap fun k =>
      cbblock (cbload B (fun c a w => uRow (Qca c a w + (Qca c a w)ᵀ) k))
        (alwaysL [Gate.cz B.t (o k)])) ++
    cxRegU o ++ czRegV o ++
      cbblock (cbload B (fun c a w => uQuad (Qca c a w))) (alwaysL [Gate.z B.t])

theorem selG_cbselCorr (B : BWires ι Cz Ch) (o : Fin m → ι)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    Circ.bselCorr B o Qca u v = selG (cbselCorr B o Qca) (teleRec u v) := by
  simp only [cbselCorr, selG_append, selG_flatMap, selG_cbblock, selG_cbload, selG_alwaysL,
    selG_cxRegU, selG_czRegV, eval_uRow, eval_uQuad, Circ.bselCorr]

lemma csize_cbselCorr (B : BWires ι Cz Ch) (o : Fin m → ι)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) :
    csize (cbselCorr B o Qca) ≤
      40 * (m + 1) ^ 3 * (Fintype.card Cz + 1) * (Fintype.card Ch + 1) := by
  set A := Fintype.card Cz with hA
  set H := Fintype.card Ch with hH
  have hrow : ∀ k, csize (cbblock (cbload B (fun c a w => uRow (Qca c a w + (Qca c a w)ᵀ) k))
      (alwaysL [Gate.cz B.t (o k)])) ≤ 2 * (A * (4 * (H * (1 + 2 * (1 + m))) + 6)) + 2 := by
    intro k
    have := csize_cbload B (fun c a w => uRow (Qca c a w + (Qca c a w)ᵀ) k) (K := 1 + m)
      fun c a w => size_uRow _ _
    rw [← hA, ← hH] at this
    simp only [cbblock, csize_append, csize_reverse, csize_alwaysL, List.length_singleton]
    omega
  have hq : csize (cbblock (cbload B (fun c a w => uQuad (Qca c a w))) (alwaysL [Gate.z B.t])) ≤
      2 * (A * (4 * (H * (1 + 2 * (1 + m * m))) + 6)) + 2 := by
    have := csize_cbload B (fun c a w => uQuad (Qca c a w)) (K := 1 + m * m)
      fun c a w => size_uQuad _
    rw [← hA, ← hH] at this
    simp only [cbblock, csize_append, csize_reverse, csize_alwaysL, List.length_singleton]
    omega
  have hsum : csize ((List.finRange m).flatMap fun k =>
      cbblock (cbload B (fun c a w => uRow (Qca c a w + (Qca c a w)ᵀ) k))
        (alwaysL [Gate.cz B.t (o k)])) ≤
      m * (2 * (A * (4 * (H * (1 + 2 * (1 + m))) + 6)) + 2) := by
    rw [csize_flatMap]
    have := List.sum_le_card_nsmul ((List.finRange m).map fun k => csize
      (cbblock (cbload B (fun c a w => uRow (Qca c a w + (Qca c a w)ᵀ) k))
        (alwaysL [Gate.cz B.t (o k)])))
      (2 * (A * (4 * (H * (1 + 2 * (1 + m))) + 6)) + 2) (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨k, -, rfl⟩ := hx
        exact hrow k)
    simpa using this
  have hx := csize_cxRegU (ι := ι) o
  have hz := csize_czRegV (ι := ι) o
  simp only [cbselCorr, csize_append]
  have key : m * (2 * (A * (4 * (H * (1 + 2 * (1 + m))) + 6)) + 2) + 3 * m + 3 * m +
      (2 * (A * (4 * (H * (1 + 2 * (1 + m * m))) + 6)) + 2) ≤
      40 * (m + 1) ^ 3 * (A + 1) * (H + 1) := by
    have e1 : m * (2 * (A * (4 * (H * (1 + 2 * (1 + m))) + 6)) + 2) + 3 * m + 3 * m +
        (2 * (A * (4 * (H * (1 + 2 * (1 + m * m))) + 6)) + 2) =
        A * H * (32 * m * m + 24 * m + 24) + A * (12 * m + 12) + (8 * m + 2) := by
      ring
    rw [e1]
    have hP : 1 ≤ (A + 1) * (H + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hAH : A * H ≤ (A + 1) * (H + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hA' : A ≤ (A + 1) * (H + 1) :=
      le_trans (Nat.le_succ A) (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))
    have h7 : 32 * m * m + 24 * m + 24 + (12 * m + 12) + (8 * m + 2) ≤ 40 * (m + 1) ^ 3 := by
      have e4 : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by ring
      rw [e4]
      nlinarith [Nat.zero_le (m * m * m)]
    calc A * H * (32 * m * m + 24 * m + 24) + A * (12 * m + 12) + (8 * m + 2)
        ≤ (A + 1) * (H + 1) * (32 * m * m + 24 * m + 24) + (A + 1) * (H + 1) * (12 * m + 12) +
            (A + 1) * (H + 1) * (8 * m + 2) := by
          have i1 := Nat.mul_le_mul_right (32 * m * m + 24 * m + 24) hAH
          have i2 := Nat.mul_le_mul_right (12 * m + 12) hA'
          have i3 := Nat.mul_le_mul_right (8 * m + 2) hP
          simp only [one_mul] at i3
          omega
      _ = (A + 1) * (H + 1) * (32 * m * m + 24 * m + 24 + (12 * m + 12) + (8 * m + 2)) := by ring
      _ ≤ (A + 1) * (H + 1) * (40 * (m + 1) ^ 3) := Nat.mul_le_mul_left _ h7
      _ = 40 * (m + 1) ^ 3 * (A + 1) * (H + 1) := by ring
  omega

end Bilin

/-! ### The teleportation gadgets are described -/

namespace Describes

@[irreducible] noncomputable def teleport_selCorr (a r o : Fin m → ι) (e : Bits (Fin L) → ι) (t : ι)
    (Q : Bits (Fin L) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Describes (Circ.teleport a r o (Circ.selCorr e t o Q))
      (3 * m + 6 * (m + 1) ^ 2 * 2 ^ L) := by
  refine (teleport a r o (cselCorr e t o Q) (selG_cselCorr e t o Q)).mono ?_
  have := csize_cselCorr e t o Q
  have h : ((3 * m + csize (cselCorr e t o Q) : ℕ) : ℝ) ≤ ((3 * m + 6 * (m + 1) ^ 2 * 2 ^ L : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  exact h.trans (by push_cast; exact le_rfl)

@[irreducible] noncomputable def teleport_selCorrS (a r o : Fin m → ι) (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι)
    (s t : ι) (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Describes (Circ.teleport a r o (Circ.selCorrS ez eh s t o Q))
      (3 * m + 16 * (m + 1) ^ 3 * 2 ^ Lz * 2 ^ Lh) := by
  refine (teleport a r o (cselCorrS ez eh s t o Q) (selG_cselCorrS ez eh s t o Q)).mono ?_
  have := csize_cselCorrS ez eh s t o Q
  have h : ((3 * m + csize (cselCorrS ez eh s t o Q) : ℕ) : ℝ) ≤
      ((3 * m + 16 * (m + 1) ^ 3 * 2 ^ Lz * 2 ^ Lh : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  exact h.trans (by push_cast; exact le_rfl)

@[irreducible] noncomputable def teleport_modCorr (a r o : Fin m → ι) (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (w : ι) :
    Describes (Circ.teleport a r o (Circ.modCorr Q o w)) (3 * m + 8 * (m + 1) ^ 3) := by
  refine (teleport a r o (cmodCorr Q o w) (selG_cmodCorr Q o w)).mono ?_
  have := csize_cmodCorr Q o w
  have h : ((3 * m + csize (cmodCorr Q o w) : ℕ) : ℝ) ≤ ((3 * m + 8 * (m + 1) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  exact h.trans (by push_cast; exact le_rfl)

@[irreducible] noncomputable def teleport_bselCorr {Cz Ch : Type*} [Fintype Cz] [Fintype Ch] (a r o : Fin m → ι)
    (B : BWires ι Cz Ch) (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Describes (Circ.teleport a r o (Circ.bselCorr B o Qca))
      (3 * m + 40 * (m + 1) ^ 3 * (Fintype.card Cz + 1) * (Fintype.card Ch + 1)) := by
  refine (teleport a r o (cbselCorr B o Qca) (selG_cbselCorr B o Qca)).mono ?_
  have := csize_cbselCorr B o Qca
  have h : ((3 * m + csize (cbselCorr B o Qca) : ℕ) : ℝ) ≤
      ((3 * m + 40 * (m + 1) ^ 3 * (Fintype.card Cz + 1) * (Fintype.card Ch + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  exact h.trans (by push_cast; exact le_rfl)

end Describes

end Graded
