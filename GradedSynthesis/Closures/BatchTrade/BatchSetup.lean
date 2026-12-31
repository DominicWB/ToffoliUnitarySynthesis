import GradedSynthesis.Algo.ImplTrade

/-!
# Deriving the batched selector from the counted size records

The first size record supplies the public k and q. Compute b before the second
record, since that record needs group precision 2^b − 3. The second record
supplies the work width and the number of temporaries. Every leaf can read
the same immutable list of offsets, materialised once in setup.
-/

namespace Graded.Algo.X.SizeCount

open Exec Upper Gen Gen.BatchD

/-- Compute the label width, group precision and shared offsets.
The minimum can be taken before the batch record is available. -/
def groupC (k q : ℕ) : Cnt (ℕ × ℕ × List ℕ) := do
  let L ← addN k 1
  let w ← addN q q
  let lt ← ltC L w
  let b := cond lt L w
  let n ← pow2C b
  let pg ← subC n 3
  let ix ← Gen.rangeC n
  tick n
  pure (L, pg, ix)

lemma group_width (N p : ℕ) :
    cond (decide (kOf p + 1 < qOf N + qOf N)) (kOf p + 1) (qOf N + qOf N) =
      Batch.bOf N p := by
  by_cases h : kOf p + 1 < qOf N + qOf N <;> simp [h, Batch.bOf] <;> omega

theorem groupC_val (N p : ℕ) :
    (groupC (kOf p) (qOf N)).val =
      (kOf p + 1, Gen.BatchD.pG N p, List.range (2 ^ Batch.bOf N p)) := by
  have hb : Batch.bOf N p - 1 + 1 = Batch.bOf N p := by have := two_le_bOf N p; omega
  simp only [groupC, val_bind, addN_val, ltC_val, pow2C_val, subC_val,
    rangeC_val', val_pure]
  rw [group_width N p]
  simp only [Gen.BatchD.pG, BinSel.pB, hb]

/-- The charge includes the counted increments and a unit per list cell. -/
theorem groupC_cost (N p : ℕ) :
    (groupC (kOf p) (qOf N)).cost =
      Exec.cN (kOf p) 1 + (Exec.cN (qOf N) (qOf N) +
      (Exec.cN (kOf p + 1) (qOf N + qOf N) + ((pow2C (Batch.bOf N p)).cost +
      (Exec.cN (2 ^ Batch.bOf N p) 3 + ((Gen.rangeC (2 ^ Batch.bOf N p)).cost +
        2 ^ Batch.bOf N p))))) := by
  simp only [groupC, cost_bind, addN_cost, addN_val, ltC_cost, ltC_val,
    pow2C_val, subC_cost, cost_tick, cost_pure, Nat.add_zero]
  rw [group_width N p]

/-- The shared range is paid even when the generator reads it many times. -/
theorem groupC_cells (N p : ℕ) :
    (groupC (kOf p) (qOf N)).val.2.2.length = 2 ^ Batch.bOf N p ∧
    2 ^ Batch.bOf N p ≤ (groupC (kOf p) (qOf N)).cost := by
  rw [groupC_val, groupC_cost]
  exact ⟨List.length_range, by omega⟩

theorem groupC_poly : PolyNP fun N p => (groupC (kOf p) (qOf N)).cost := by
  refine PolyNP.mono (g := fun N p =>
      4 * cB (ZT N p) + (kOf p + 1) * cB (ZT N p) +
      2 ^ (kOf p + 1) * cB (ZT N p) + 2 ^ (kOf p + 1)) ?_ ?_
  · have := PolyNP.cB poly_ZT
    poly
  intro N p _ _
  obtain ⟨hk, _, h₃, h₄⟩ := ZT_facts N p
  have hb := Batch.bOf_le N p
  have hpow := two_pow_bOf_le N p
  have hlt : 2 ^ Batch.bOf N p < 2 ^ ZT N p :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have a := cN_le_cB (show kOf p < 2 ^ ZT N p by omega) (show 1 < 2 ^ ZT N p by omega)
  have b := cN_le_cB (show qOf N < 2 ^ ZT N p by omega) (show qOf N < 2 ^ ZT N p by omega)
  have c := cN_le_cB (show kOf p + 1 < 2 ^ ZT N p by omega)
    (show qOf N + qOf N < 2 ^ ZT N p by omega)
  have d := cN_le_cB hlt (show 3 < 2 ^ ZT N p by omega)
  have e := (pow2C_cost_le (Batch.bOf N p)).trans
    (Nat.mul_le_mul hb (cB_mono (show Batch.bOf N p + 1 ≤ ZT N p by omega)))
  have f := (Gen.rangeC_cost_le' hlt).trans (Nat.mul_le_mul_right _ hpow)
  rw [groupC_cost]
  omega

/-- Input record, batch record, label width, offsets, then (b, J, t, nl). -/
abbrev BatchData := Root.SelN × Root.SelN × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def batchSetupC (N p : ℕ) : Cnt BatchData := do
  let s ← sizesXC N p
  let g ← groupC s.1.k s.1.q
  let a ← sizesXC N g.2.1
  let pars ← batchParC s.1.k s.1.q a.1.nW a.1.t
  pure (s.1, a.1, g.1, g.2.2, pars)

/-- Both arguments formerly passed as uncharged parameters are projections of the paid record. -/
theorem batch_sizes (N p : ℕ) :
    (sizesXC N (Gen.BatchD.pG N p)).val.1.nW = wN Level.KX N ∧
    (sizesXC N (Gen.BatchD.pG N p)).val.1.t = t0X N (Batch.bOf N p) := by
  rw [sizesXC_val]
  refine ⟨rfl, ?_⟩
  change t0X N (kOf (Gen.BatchD.pG N p) + 1) = _
  rw [kOf_pG, Nat.sub_add_cancel (one_le_bOf N p)]

theorem batchSetupC_val (N p : ℕ) :
    (batchSetupC N p).val =
      (GX.SelX N p, GX.SelX N (Gen.BatchD.pG N p), kOf p + 1, List.range (2 ^ Batch.bOf N p),
        Batch.bOf N p, jOf N p, tBat N p, nlX N p) := by
  obtain ⟨hw, ht⟩ := batch_sizes N p
  have hq : (sizesXC N p).val.1.q = qOf N := by rw [sizesXC_val]; rfl
  have hk : (sizesXC N p).val.1.k = kOf p := by rw [sizesXC_val]; rfl
  simp only [batchSetupC, val_bind, val_pure, hk, hq, groupC_val, hw, ht, batchParC_val]
  rw [sizesXC_val, sizesXC_val]

theorem batchSetupC_cost (N p : ℕ) :
    (batchSetupC N p).cost = (sizesXC N p).cost + (groupC (kOf p) (qOf N)).cost +
      (sizesXC N (Gen.BatchD.pG N p)).cost +
      (batchParC (kOf p) (qOf N) (wN Level.KX N) (t0X N (Batch.bOf N p))).cost := by
  obtain ⟨hw, ht⟩ := batch_sizes N p
  have hq : (sizesXC N p).val.1.q = qOf N := by rw [sizesXC_val]; rfl
  have hk : (sizesXC N p).val.1.k = kOf p := by rw [sizesXC_val]; rfl
  simp only [batchSetupC, cost_bind, cost_pure, hk, hq, groupC_val, hw, ht]
  omega

/-- The offsets are shared. Each leaf pays its own shifted indices and annotations. -/
noncomputable def annShared (N l : ℕ) (o : Out N) (G : ℕ) (ix : List ℕ) :
    Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a0 ← GX.annX (GX.RX N) N o G
  let _ ← pow2C (l + 1)
  let js ← mapC (fun j => addN G j) ix
  let annL ← mapC (GX.annX (GX.RX N) N o) js
  pure (a0, annL)

theorem annShared_eq (N l : ℕ) (o : Out N) (G : ℕ) :
    annShared N l o G (List.range (2 ^ (l + 1))) = annLG (GX.RX N) N l o G := by
  unfold annShared annLG
  have eq {α : Type} {x y : Cnt α} (hv : x.val = y.val) (hc : x.cost = y.cost) : x = y := by
    cases x; cases y; congr
  apply eq <;> simp only [cost_bind, val_bind, pow2C_val]

noncomputable def sharedLeaf (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → InvG.IRk) (N : ℕ)
    (o : Out N) (s : Root.SelN) (ix : List ℕ) (G : ℕ) : Cnt (Prg LRule ℕ) := do
  let A ← annShared N s.k o G ix
  leafR s (BinSel.fmB (GX.RX N) s.k A)
    (BinSel.callGB (GX.RX N) (rkI N) (GX.plIX N) N s.k (BinSel.famB s.k A))

/-- The generator consumes the two size records, offsets and tree parameters from setup. -/
noncomputable def genFromBatch (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → InvG.IRk)
    (N : ℕ) (o : Out N) (data : BatchData) : Cnt (Prg LRule ℕ) :=
  let (s, a, L, ix, b, J, t, nl) := data
  do
    let d ← treeR (sharedLeaf rkI N o a ix) nl J L 0
    Gen.Amp.ampR s.q a.nW s.k t (θR s.q a.nW s.k b J t nl) d

noncomputable def genFTS (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → InvG.IRk) (N p : ℕ)
    (_M : InMat N) (o : Out N) : Cnt (Prg LRule ℕ) :=
  genFromBatch rkI N o (batchSetupC N p).val

/-- Equality in Cnt preserves the generator charge as well as its output. -/
theorem genFTS_eq (rkI : ℕ → ℕ → ℕ → ℕ → ℕ → InvG.IRk) : genFTS rkI = genFT rkI := by
  funext N p M o
  have he : sharedLeaf rkI N o (GX.SelX N (Gen.BatchD.pG N p)) (List.range (2 ^ Batch.bOf N p)) =
      leafG (GX.RX N) (rkI N) (GX.plIX N) N (Batch.bOf N p - 1) o := by
    funext G
    simp only [sharedLeaf, GX.SelX, Root.SelN.of_k, kOf_pG, leafG]
    have ha := annShared_eq N (Batch.bOf N p - 1) o G
    rw [Nat.sub_add_cancel (one_le_bOf N p)] at ha
    rw [ha]
  unfold genFTS
  rw [batchSetupC_val]
  simp only [genFromBatch, he]
  rfl

end Graded.Algo.X.SizeCount
