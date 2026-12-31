import GradedSynthesis.Closures.HighPrecisionMachine.Description

/-!
# Writing the batched selection circuit (Proposition E.1)

We write the encoding `bigV` of the complete selection circuit of Proposition E.1 on the bit
machine, given the encodings of the selection circuits of all groups of programs. All generators
(`CompileV3.Gen`) run in polynomial time in the size of their context.

* `LayGen`: generators for the numbers that determine the layout, and for the wire numbers;
* `genMoveN`: the move gates;
* `genTreeV`: the traversal, one level at a time: the encodings for all groups at depth `j + 1`
  combine those at depth `j` in pairs with the mask gates between them;
* `genBigV`: the complete selection circuit.
-/

set_option synthInstance.maxSize 1024

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3 BitWhile

universe u

variable {Γ : GenCtx.{u}} {q w b' J T : Γ.X → ℕ}

/-- Generators for the numbers that determine the layout for groups of `2 ^ (b' + 1)`
programs. -/
structure LayGen (Γ : GenCtx.{u}) (q w b' J T : Γ.X → ℕ) where
  gq : Gen Γ fun x => valOfNat (q x)
  gw : Gen Γ fun x => valOfNat (w x)
  gb : Gen Γ fun x => valOfNat (b' x)
  gJ : Gen Γ fun x => valOfNat (J x)
  gT : Gen Γ fun x => valOfNat (T x)

namespace LayGen

/-- The layout inside a family indexed by `i < n x`. -/
def fin (G : LayGen Γ q w b' J T) {n : Γ.X → ℕ} (hn : Small Γ n) :
    LayGen (Gen.finArgCtx Γ n hn) (fun z => q z.x) (fun z => w z.x) (fun z => b' z.x)
      (fun z => J z.x) (fun z => T z.x) :=
  ⟨Gen.liftFin G.gq, Gen.liftFin G.gw, Gen.liftFin G.gb, Gen.liftFin G.gJ, Gen.liftFin G.gT⟩

/-- The layout inside the step of an iteration. -/
def step (G : LayGen Γ q w b' J T) {n : Γ.X → ℕ} {s : Γ.X → ℕ → Val} (hn : Small Γ n)
    (hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)) :
    LayGen (Gen.scanStepCtx Γ n s hn hs) (fun z => q z.x) (fun z => w z.x) (fun z => b' z.x)
      (fun z => J z.x) (fun z => T z.x) :=
  ⟨Gen.liftScan G.gq, Gen.liftScan G.gw, Gen.liftScan G.gb, Gen.liftScan G.gJ, Gen.liftScan G.gT⟩

variable (G : LayGen Γ q w b' J T)

/-- The number of persistent wires of a group. -/
def pers : Gen Γ fun x => valOfNat (2 + (b' x + 1) + q x + w x) :=
  Gen.addNat (Gen.addNat (Gen.addNat (Gen.constNat 2) (Gen.addNat G.gb (Gen.constNat 1))) G.gq)
    G.gw

/-- The number `zone`. -/
def zone : Gen Γ fun x => valOfNat (zone (q x) (w x) (b' x + 1) (T x)) := Gen.addNat G.pers G.gT

/-- The number `base`. -/
def base : Gen Γ fun x => valOfNat (base (q x) (w x) (b' x + 1) (J x) (T x)) :=
  Gen.addNat G.zone G.gJ

/-- The wire numbers `mo`. -/
def mo {j m : Γ.X → ℕ} (gj : Gen Γ fun x => valOfNat (j x)) (gm : Gen Γ fun x => valOfNat (m x)) :
    Gen Γ fun x => valOfNat (mo (q x) (w x) (b' x + 1) (J x) (T x) (j x) (m x)) :=
  Gen.congr (Gen.ite (Gen.leNat gj (Gen.constNat 0)) gm
      (Gen.addNat (Gen.addNat (Gen.addNat G.base G.zone) (Gen.mulNat (Gen.constNat 2) gj)) gm))
    fun x => by
      unfold HighPrecisionMachine.mo
      by_cases h : j x = 0 <;> simp [h]

/-- The wire numbers `src`. -/
def src {p : Γ.X → ℕ} (gp : Gen Γ fun x => valOfNat (p x)) :
    Gen Γ fun x => valOfNat (src (q x) (w x) (b' x + 1) (J x) (T x) (p x)) :=
  Gen.congr (Gen.ite (Gen.ltNat gp G.zone) (Gen.addNat G.base gp) gp) fun x => by
    unfold HighPrecisionMachine.src
    by_cases h : p x < HighPrecisionMachine.zone (q x) (w x) (b' x + 1) (T x) <;> simp [h]

/-- The wire numbers `bigPos`. -/
def bigPos {i : Γ.X → ℕ} (gi : Gen Γ fun x => valOfNat (i x)) :
    Gen Γ fun x => valOfNat (bigPos (b' x + 1) (J x) (i x)) :=
  Gen.congr (Gen.ite (Gen.ltNat gi (Gen.addNat (Gen.constNat 2)
    (Gen.addNat G.gb (Gen.constNat 1)))) gi (Gen.addNat gi G.gJ)) fun x => by
    unfold HighPrecisionMachine.bigPos
    by_cases h : i x < 2 + (b' x + 1) <;> simp [h]

/-- The wire numbers `tgt`. -/
def tgt {i : Γ.X → ℕ} (gi : Gen Γ fun x => valOfNat (i x)) :
    Gen Γ fun x => valOfNat (tgt (q x) (w x) (b' x + 1) (J x) (T x) (i x)) :=
  Gen.congr (Gen.ite (Gen.ltNat gi (Gen.constNat 2)) (G.mo G.gJ gi) gi) fun x => by
    unfold HighPrecisionMachine.tgt
    by_cases h : i x < 2 <;> simp [h]

end LayGen

/-! ### The move gates -/

private lemma valOfFinVec_id {n : ℕ} (f : Fin n → Val) :
    valOfFinVec id f = .arr (List.ofFn f) := by
  simp [valOfFinVec, valOfList]

/-- Write the gates `moveG`. -/
def genMoveG {m : Γ.X → ℕ} (c t : ∀ x, Fin (m x) → ℕ) (gm : Gen Γ fun x => valOfNat (m x))
    (hm : Small Γ m)
    (gc : Gen (Gen.finArgCtx Γ m hm) fun z => valOfNat (c z.x ⟨z.i, z.hi⟩))
    (gt : Gen (Gen.finArgCtx Γ m hm) fun z => valOfNat (t z.x ⟨z.i, z.hi⟩)) :
    Gen Γ fun x => .arr ((moveG (c x) (t x)).map (gateValOf id)) :=
  Gen.congr
    (Gen.appendArr
      (Gen.congr (Gen.tabulate m (fun x i => gateValOf id (Gate.cnot (c x i) (t x i))) gm hm
        (Gen.gateCnot (w := fun _ => (id : ℕ → ℕ)) gc gt)) fun _ => valOfFinVec_id _)
      (Gen.congr (Gen.tabulate m (fun x i => gateValOf id (Gate.cnot (t x i) (c x i))) gm hm
        (Gen.gateCnot (w := fun _ => (id : ℕ → ℕ)) gt gc)) fun _ => valOfFinVec_id _))
    fun x => by
      simp only [moveG, List.map_append, List.map_map, List.ofFn_eq_map]
      rfl

/-- Write the move gates `moveN`. -/
def genMoveN (G : LayGen Γ q w b' J T)
    (hm : Small Γ fun x => zone (q x) (w x) (b' x + 1) (T x)) :
    Gen Γ fun x => gateListValOf id (moveN (q x) (w x) (b' x + 1) (J x) (T x)) :=
  have hp : Small Γ fun x => 2 + (b' x + 1) + q x + w x :=
    Small.mono hm fun _ => Nat.le_add_right _ _
  Gen.congr
    (Gen.appendArr
      (genMoveG (fun x (i : Fin (zone (q x) (w x) (b' x + 1) (T x))) => i.1)
        (fun x i => base (q x) (w x) (b' x + 1) (J x) (T x) + i.1) G.zone hm Gen.finIdx
        (Gen.addNat (Gen.liftFin G.base) Gen.finIdx))
      (genMoveG
        (fun x (i : Fin (2 + (b' x + 1) + q x + w x)) =>
          src (q x) (w x) (b' x + 1) (J x) (T x) (bigPos (b' x + 1) (J x) i.1))
        (fun x i => tgt (q x) (w x) (b' x + 1) (J x) (T x) i.1) G.pers hp
        ((G.fin hp).src ((G.fin hp).bigPos Gen.finIdx)) ((G.fin hp).tgt Gen.finIdx)))
    fun x => by rw [← List.map_append]; rfl

/-! ### The mask gates -/

/-- The numbers of the wires on which the masks at level `j` act. -/
abbrev maskW (q w b' J T j : ℕ) : QS (b' + j + 1) (Fin q ⊕ Fin w) → ℕ :=
  posQ q w (b' + 1) J T j (b' + j + 1)

section Mask

variable (G : LayGen Γ q w b' J T) {j : Γ.X → ℕ} (gj : Gen Γ fun x => valOfNat (j x))

/-- The number of the wire of the top label bit at level `j`. -/
def genTop : Gen Γ fun x => valOfNat (maskW (q x) (w x) (b' x) (J x) (T x) (j x) qtop) :=
  Gen.congr (G.src (Gen.addNat (Gen.constNat 2)
    (Gen.addNat (Gen.addNat G.gb gj) (Gen.constNat 1)))) fun x => by
    simp only [posQ, qtop, Fin.val_last]
    rw [if_neg (by omega)]

/-- The Toffoli gate of the mask for mode bit `m`. -/
def genMaskTof (m : Fin 2) : Gen Γ fun x => gateValOf (maskW (q x) (w x) (b' x) (J x) (T x) (j x))
    (Gate.toffoli (qmu m) qtop (qm m)) :=
  Gen.gateTof (w := fun x => maskW (q x) (w x) (b' x) (J x) (T x) (j x))
    (Gen.congr (G.mo (Gen.addNat gj (Gen.constNat 1)) (Gen.constNat m.1)) fun _ => rfl)
    (genTop G gj) (Gen.congr (G.mo gj (Gen.constNat m.1)) fun _ => rfl)

/-- The bit flip of the top label bit. -/
def genMaskX : Gen Γ fun x => gateValOf (maskW (q x) (w x) (b' x) (J x) (T x) (j x))
    (Gate.x qtop) :=
  Gen.gateX (w := fun x => maskW (q x) (w x) (b' x) (J x) (T x) (j x)) (genTop G gj)

/-- Write the mask by the top label bit. -/
def genMask1 : Gen Γ fun x => maskV (q x) (w x) (b' x) (J x) (T x) (j x) mask1 :=
  Gen.congr (Gen.arr2 (Gen.constInt 0) (Gen.arr2 (genMaskTof G gj 0) (genMaskTof G gj 1)))
    fun _ => rfl

/-- Write the mask by the complement of the top label bit. -/
def genMask0 : Gen Γ fun x => maskV (q x) (w x) (b' x) (J x) (T x) (j x) mask0 :=
  Gen.congr (Gen.arr2 (Gen.constInt 0) (Gen.arr4 (genMaskX G gj) (genMaskTof G gj 0)
    (genMaskTof G gj 1) (genMaskX G gj))) fun _ => rfl

/-- Write the change from one mask to the other. -/
def genMask01 : Gen Γ fun x => maskV (q x) (w x) (b' x) (J x) (T x) (j x) (mask0 ++ mask1) :=
  Gen.congr (Gen.arr2 (Gen.constInt 0) (Gen.appendArr
    (Gen.arr4 (genMaskX G gj) (genMaskTof G gj 0) (genMaskTof G gj 1) (genMaskX G gj))
    (Gen.arr2 (genMaskTof G gj 0) (genMaskTof G gj 1)))) fun _ => rfl

end Mask

/-! ### The traversal -/

/-- Write a sequential composition. -/
def genSeqV {f g : Γ.X → Val} (gf : Gen Γ f) (gg : Gen Γ g) : Gen Γ fun x => seqV (f x) (g x) :=
  Gen.congr (Gen.arr3 (Gen.constInt 3) gf gg) fun _ => rfl

private lemma bitLen_seqV (a b : Val) : (seqV a b).bitLen = 8 + a.bitLen + b.bitLen := by
  have h3 : (Val.int 3).bitLen = 4 := by decide
  simp only [seqV, Val.bitLen_arr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3]
  omega

/-- The encoding of the traversal is not much longer than those of its groups together. -/
private lemma bitLen_treeV_le {q w b' J T B M : ℕ} {lv : ℕ → Val}
    (hlv : ∀ g < 2 ^ J, (lv g).bitLen ≤ B)
    (hM : ∀ j < J, (maskV q w b' J T j mask0).bitLen +
      (maskV q w b' J T j (mask0 ++ mask1)).bitLen + (maskV q w b' J T j mask1).bitLen ≤ M) :
    ∀ j ≤ J, ∀ g, (g + 1) * 2 ^ j ≤ 2 ^ J →
      (treeV q w b' J T lv j g).bitLen + (M + 32) ≤ 2 ^ j * (B + (M + 32))
  | 0, _, g, hg => by
    have := hlv g (by omega)
    simp only [treeV]
    omega
  | j + 1, hj, g, hg => by
    have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have e₁ : (2 * g + 1 + 1) * 2 ^ j = (g + 1) * 2 ^ (j + 1) := by ring
    have h₀ := bitLen_treeV_le hlv hM j (by omega) (2 * g)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) (e₁.trans_le hg))
    have h₁ := bitLen_treeV_le hlv hM j (by omega) (2 * g + 1) (e₁.trans_le hg)
    have hm := hM j (by omega)
    have e₂ : 2 ^ (j + 1) * (B + (M + 32)) = 2 ^ j * (B + (M + 32)) + 2 ^ j * (B + (M + 32)) := by
      ring
    simp only [treeV, bitLen_seqV]
    omega

/-- The encodings of the traversals of depth `j` for all groups. -/
def levelV (q w b' J T : ℕ) (lv : ℕ → Val) (j : ℕ) : Val :=
  valOfFinVec id fun g : Fin (2 ^ (J - j)) => treeV q w b' J T lv j g.1

private lemma bitLen_levelV_le {q w b' J T B M : ℕ} {lv : ℕ → Val}
    (hlv : ∀ g < 2 ^ J, (lv g).bitLen ≤ B)
    (hM : ∀ j < J, (maskV q w b' J T j mask0).bitLen +
      (maskV q w b' J T j (mask0 ++ mask1)).bitLen + (maskV q w b' J T j mask1).bitLen ≤ M)
    {j : ℕ} (hj : j ≤ J) :
    (levelV q w b' J T lv j).bitLen ≤ 1 + (2 ^ J + 2 ^ J * (B + (M + 32))) := by
  have hpow : 2 ^ (J - j) * 2 ^ j = 2 ^ J := by rw [← pow_add]; congr 1; omega
  have h := bitLen_valOfFinVec_le (enc := id)
    (f := fun g : Fin (2 ^ (J - j)) => treeV q w b' J T lv j g.1) (B := 2 ^ j * (B + (M + 32)))
    fun g => le_trans (Nat.le_add_right _ (M + 32)) (bitLen_treeV_le hlv hM j hj g.1
      (by rw [← hpow]; exact Nat.mul_le_mul_right _ g.2))
  refine h.trans ?_
  have e : 2 ^ (J - j) * (1 + 2 ^ j * (B + (M + 32))) =
      2 ^ (J - j) + 2 ^ J * (B + (M + 32)) := by rw [← hpow]; ring
  have hle : 2 ^ (J - j) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  omega

private lemma mask_small (G : LayGen Γ q w b' J T) (hJ : Small Γ J) :
    ∃ M : Γ.X → ℕ, Small Γ M ∧ ∀ x, ∀ j < J x,
      (maskV (q x) (w x) (b' x) (J x) (T x) j mask0).bitLen +
        (maskV (q x) (w x) (b' x) (J x) (T x) j (mask0 ++ mask1)).bitLen +
        (maskV (q x) (w x) (b' x) (J x) (T x) j mask1).bitLen ≤ M x := by
  obtain ⟨k₀, h₀⟩ := (genMask0 (G.fin hJ) Gen.finIdx).small
  obtain ⟨k₁, h₁⟩ := (genMask01 (G.fin hJ) Gen.finIdx).small
  obtain ⟨k₂, h₂⟩ := (genMask1 (G.fin hJ) Gen.finIdx).small
  exact ⟨fun x => polyBd k₀ (Γ.size x) + polyBd k₁ (Γ.size x) + polyBd k₂ (Γ.size x),
    Small.add (Small.add ⟨k₀, fun _ => le_rfl⟩ ⟨k₁, fun _ => le_rfl⟩) ⟨k₂, fun _ => le_rfl⟩,
    fun x j hj => Nat.add_le_add (Nat.add_le_add (h₀ ⟨x, j, hj⟩) (h₁ ⟨x, j, hj⟩)) (h₂ ⟨x, j, hj⟩)⟩

private lemma levelV_small (G : LayGen Γ q w b' J T) (hJ : Small Γ J)
    (hJ2 : Small Γ fun x => 2 ^ J x) {lv : Γ.X → ℕ → Val}
    (gl : Gen (Gen.finArgCtx Γ (fun x => 2 ^ J x) hJ2) fun z => lv z.x z.i) :
    ∃ k, ∀ x j, j ≤ J x → (levelV (q x) (w x) (b' x) (J x) (T x) (lv x) j).bitLen ≤
      polyBd k (Γ.size x) := by
  obtain ⟨kB, hB⟩ := gl.small
  obtain ⟨M, hMs, hM⟩ := mask_small G hJ
  obtain ⟨k, hk⟩ := Small.add (Small.const 1) (Small.add hJ2 (Small.mul hJ2
    (Small.add (f := fun x => polyBd kB (Γ.size x)) ⟨kB, fun _ => le_rfl⟩
      (Small.add hMs (Small.const 32)))))
  exact ⟨k, fun x j hj => le_trans
    (bitLen_levelV_le (fun g hg => hB ⟨x, g, hg⟩) (hM x) hj) (hk x)⟩

/-- **Write the traversal** of all groups, one level at a time. -/
def genTreeV (G : LayGen Γ q w b' J T) (hJ : Small Γ J) (hJ2 : Small Γ fun x => 2 ^ J x)
    {lv : Γ.X → ℕ → Val}
    (gl : Gen (Gen.finArgCtx Γ (fun x => 2 ^ J x) hJ2) fun z => lv z.x z.i) :
    Gen Γ fun x => treeV (q x) (w x) (b' x) (J x) (T x) (lv x) (J x) 0 :=
  let s : Γ.X → ℕ → Val := fun x => levelV (q x) (w x) (b' x) (J x) (T x) (lv x)
  have hs := levelV_small G hJ hJ2 gl
  let Δ := Gen.scanStepCtx Γ J s hJ hs
  let n : Δ.X → ℕ := fun z => 2 ^ (J z.x - (z.i + 1))
  have hn : Small Δ n := by
    obtain ⟨k, hk⟩ := hJ2
    exact ⟨k, fun z => le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) (hk z.x)⟩
  have hJΔ : Small Δ fun z => J z.x - (z.i + 1) := by
    obtain ⟨k, hk⟩ := hJ
    exact ⟨k, fun z => le_trans (Nat.sub_le _ _) (hk z.x)⟩
  let Gz := (G.step (s := s) hJ hs).fin hn
  let gj : Gen (Gen.finArgCtx Δ n hn) fun z => valOfNat z.x.i := Gen.liftFin Gen.scanIdx
  let st : Gen (Gen.finArgCtx Δ n hn) fun z => s z.x.x z.x.i := Gen.liftFin Gen.scanState
  have hlt : ∀ z : (Gen.finArgCtx Δ n hn).X, 2 * z.i + 1 < 2 ^ (J z.x.x - z.x.i) := fun z => by
    have h₁ : z.i < 2 ^ (J z.x.x - (z.x.i + 1)) := z.hi
    have h₂ : z.x.i < J z.x.x := z.x.hi
    rw [show J z.x.x - z.x.i = (J z.x.x - (z.x.i + 1)) + 1 by omega, pow_succ]
    omega
  let half₀ : Gen (Gen.finArgCtx Δ n hn) fun z =>
      treeV (q z.x.x) (w z.x.x) (b' z.x.x) (J z.x.x) (T z.x.x) (lv z.x.x) z.x.i (2 * z.i) :=
    Gen.getFinVec (α := fun _ => Val) (enc := fun _ => id)
      (f := fun (z : (Gen.finArgCtx Δ n hn).X) g => treeV (q z.x.x) (w z.x.x) (b' z.x.x) (J z.x.x)
        (T z.x.x) (lv z.x.x) z.x.i g.1)
      st (Gen.mulNat (Gen.constNat 2) Gen.finIdx) fun z => (Nat.lt_succ_self _).trans (hlt z)
  let half₁ : Gen (Gen.finArgCtx Δ n hn) fun z =>
      treeV (q z.x.x) (w z.x.x) (b' z.x.x) (J z.x.x) (T z.x.x) (lv z.x.x) z.x.i (2 * z.i + 1) :=
    Gen.getFinVec (α := fun _ => Val) (enc := fun _ => id)
      (f := fun (z : (Gen.finArgCtx Δ n hn).X) g => treeV (q z.x.x) (w z.x.x) (b' z.x.x) (J z.x.x)
        (T z.x.x) (lv z.x.x) z.x.i g.1)
      st (Gen.addNat (Gen.mulNat (Gen.constNat 2) Gen.finIdx) (Gen.constNat 1)) hlt
  let gStep : Gen Δ fun z => s z.x (z.i + 1) :=
    Gen.tabulate n
      (fun z g => treeV (q z.x) (w z.x) (b' z.x) (J z.x) (T z.x) (lv z.x) (z.i + 1) g.1)
      (Gen.natPow (Gen.constNat 2) (Gen.subNat (Gen.liftScan G.gJ)
        (Gen.addNat Gen.scanIdx (Gen.constNat 1))) hJΔ) hn
      (genSeqV (genMask0 Gz gj) (genSeqV half₀ (genSeqV (genMask01 Gz gj)
        (genSeqV half₁ (genMask1 Gz gj)))))
  let gInit : Gen Γ fun x => s x 0 :=
    Gen.tabulate (fun x => 2 ^ J x) (fun x g => lv x g.1) (Gen.natPow (Gen.constNat 2) G.gJ hJ) hJ2
      gl
  Gen.getFinVec (α := fun _ => Val) (enc := fun _ => id)
    (f := fun x (g : Fin (2 ^ (J x - J x))) =>
      treeV (q x) (w x) (b' x) (J x) (T x) (lv x) (J x) g.1)
    (Gen.scan J s G.gJ hJ gInit hs gStep) (Gen.constNat 0) fun _ => Nat.two_pow_pos _

/-- **Write the complete selection circuit of Proposition E.1.** -/
def genBigV (G : LayGen Γ q w b' J T)
    (hm : Small Γ fun x => zone (q x) (w x) (b' x + 1) (T x)) (hJ : Small Γ J)
    (hJ2 : Small Γ fun x => 2 ^ J x) {lv : Γ.X → ℕ → Val}
    (gl : Gen (Gen.finArgCtx Γ (fun x => 2 ^ J x) hJ2) fun z => lv z.x z.i) :
    Gen Γ fun x => bigV (q x) (w x) (b' x) (J x) (T x) (lv x) :=
  genSeqV (Gen.congr (Gen.arr2 (Gen.constInt 0) (genMoveN G hm)) fun _ => rfl)
    (genSeqV (genTreeV G hJ hJ2 gl)
      (Gen.congr (Gen.arr2 (Gen.constInt 0) (Gen.reverseArr (genMoveN G hm))) fun x => by
        simp only [gateListValOf, valOfList, List.map_reverse]
        rfl))

end Graded.Paper.HighPrecisionMachine
