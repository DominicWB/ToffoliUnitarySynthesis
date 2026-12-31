import GradedSynthesis.Gen.BatchNum
import GradedSynthesis.Gen.BinSelCost

/-!
# The description of the batched circuit (Proposition E.1)

The circuit of Proposition E.1 at precision `p` is the amplified word (Lemma 9.2) around the
batched selection `Algo.X.batX N p xs` of the programs returned by the trial: a batch tree of
depth `J = kOf p + 1 − b` whose `2^J` leaves are the selection circuits of the batches of
`2^b = min(P, d²)` programs. This file generates its compact description (`Gen.Prg LRule ℕ`):

* `leafR`, **`leafR_val`**: the description of a batch: the description of the root of the
  selection on the label width `l + 1` with the wires numbered by the ranks of the selector's
  wires (`BinSel.rootB`), legalised; it expands to the selection circuit `selS` numbered by its
  ranks;
* `annLG`, `leafG`, **`leafG_val`**: the description of the batch of the programs
  `o (G + j)`, `j < 2^{l+1}`: the annotation of these programs (the offsets `G + j` computed),
  then `leafR` with the root family and the root call read from the annotation as in the binary
  selection (`BinSel.famB`, `BinSel.callGB`, `BinSel.fmB`); it expands to
  `Algo.X.selL N (l + 1)` of the programs `o (G + progIdx y)`;
* `mk0`, `mk1`, `nodeR`, `nodeR_val`: the description of an internal vertex at depth `J + 1`:
  the masks with the numbers `nl + 3 J + c` of the vertex's level, the description of the first
  half, the masks, the second half, the masks;
* `treeR`, **`treeR_val`**: the description of the batch tree: a vertex at depth `J + 1` over
  `l + 2` label bits and offset `G` has the halves at the offsets `G` and `G + 2^{l+1}` (the
  address identity `Batch.progIdx_snoc`); it expands to the batch tree `Batch.bsel` numbered by
  `nuB`;
* `nlX`, `numBat`, **`numBat_injective`**: the numbering of the wires of the amplified word of
  the batched circuit (`θf`), injective;
* **`genT`**, **`genT_val`**: the description of the circuit: the batch tree inside the
  amplified word (`Amp.ampR`, numbering `θR`); it expands to `Amp.cAmp (batX N p o)` with its
  wires numbered by `numBat`.
-/

set_option synthInstance.maxSize 65536
set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace BatchD

open Exec Graded.Precision Graded.Level Graded.Level.Pub Graded.Level.RtSel Graded.Round
  Graded.Depth Graded.Upper Graded.Batch

/-! ### The description of a batch -/

/-- **The description of a batch**: the description of the root of the selection numbered by
the ranks of the selector's wires (`BinSel.rootB`), legalised. -/
def leafR (S : Root.SelN) (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool) (cG : CallRec.NGen) :
    Cnt (Prg LRule ℕ) := do
  let d ← BinSel.rootB S fmR cG
  Prg.legalPC d

section LeafVal

variable (q : ℕ) (hl : 4095 ≤ Fintype.card (Fin q)) (l : ℕ)

/-- The number of data wires of the layout. -/
local notation "nq" => Fintype.card (Fin q)

/-- **The description of a batch expands to the selection circuit** numbered by the ranks of its
wires, if `cG` describes the root call and `fmR` computes the matrices of the root phase states. -/
theorem leafR_val (xs : Bits (Fin (l + 1)) → FDesc (walshFam nq) (kk nq + 1))
    (fmR : ℕ → ℕ → ℕ → ℕ → Cnt Bool)
    (hfm : ∀ (a : Bits (Fin ((l + 1) - (l + 1) / 2))) (b : Bits (Fin ((l + 1) / 2)))
      (i j : Fin ((plan nq).wid (kk nq + 1))),
      (fmR (Rk.rk a) (Rk.rk b) i j).val = decide (Root.rootFmX q hl l xs a b i j = 1))
    (cG : CallRec.NGen) (hcG : CallRec.Describes cG (rootCall hl (l + 1) xs)) :
    Prg.circ LRule.sem (leafR (Root.SelN.of q l) fmR cG).val =
      (selS (Fin q) hl (eDataX _ hl) (ωX hl) (l + 1) xs (Algo.eTX nq (l + 1))).map
        fun u => ((Rk.rk u : Fin (Rk.card (BinSel.SW (l + 1) (Fin q ⊕ Fin (concWork nq))
          (Fintype.card (TWRt nq (l + 1)))))) : ℕ) := by
  obtain ⟨h1, h2⟩ := Root.describes_rootGenR (plan nq) hl (kk nq + 1) ((l + 1) - (l + 1) / 2)
    ((l + 1) / 2) (ScRt nq (l + 1))
    (rootDesc (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2) (labRt (l + 1) xs))
    (rootCall hl (l + 1) xs) cG hcG fmR hfm (BinSel.gSel q hl l) (BinSel.gSel_injective q hl l)
    (Root.selPermR (2 + (l + 1)) (concWork nq) q) (BinSel.selPermR_val_gSel q hl l)
  have h3 := (congrArg (Prg.circ LRule.sem) (Prg.legalPC_val _)).trans
    ((Prg.circ_legalP _ h2).trans
      ((congrArg Circ.legal h1).trans (Circ.legal_map (BinSel.gSel_injective q hl l) _)))
  have h4 : (selS (Fin q) hl (eDataX _ hl) (ωX hl) (l + 1) xs (Algo.eTX nq (l + 1))).map
      (fun u => ((Rk.rk u : Fin (Rk.card (BinSel.SW (l + 1) (Fin q ⊕ Fin (concWork nq))
        (Fintype.card (TWRt nq (l + 1)))))) : ℕ)) =
      (Circ.legal (rootCirc (plan nq) hl (kk nq + 1) ((l + 1) - (l + 1) / 2) ((l + 1) / 2)
        (ScRt nq (l + 1)) (rootDesc (plan nq) (kk nq + 1) ((l + 1) - (l + 1) / 2)
          ((l + 1) / 2) (labRt (l + 1) xs)) (rootCall hl (l + 1) xs))).map
        (BinSel.gSel q hl l) := by
    unfold selS rootSelE
    rw [Circ.map_map, Circ.map_map]
    rfl
  simp only [leafR, val_bind]
  rw [h4]
  exact h3

end LeafVal

section Gen

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- **The annotated programs of a batch**: the annotation of the program `o G` (the default
of the lookups) and of the programs `o (G + j)`, `j < 2^{l+1}`, with the offsets `G + j`
computed. -/
noncomputable def annLG (N l : ℕ) (o : Algo.Out N) (G : ℕ) :
    Cnt (GX.ATrN N × List (GX.ATrN N)) := do
  let a0 ← GX.annX R N o G
  let P2 ← pow2C (l + 1)
  let ix ← mapC (fun j => addN G j) (List.range P2)
  let annL ← mapC (GX.annX R N o) ix
  pure (a0, annL)

/-- The annotated programs of a batch are those of the programs shifted by the offset. -/
lemma annLG_val (N l : ℕ) (o : Algo.Out N) (G : ℕ) :
    (annLG R N l o G).val = (BinSel.annLB R N l fun j => o (G + j)).val := by
  simp only [annLG, BinSel.annLB, val_bind, pow2C_val, mapC_val, addN_val, val_pure,
    List.map_map]
  rfl

/-- **The description of the batch at the offset `G`** of the programs `o`, on the label width
`l + 1`: the annotation of the programs `o (G + j)`, then the description of the root of the
selection with the root family and the root call read from the annotation. -/
noncomputable def leafG (N l : ℕ) (o : Algo.Out N) (G : ℕ) : Cnt (Prg LRule ℕ) := do
  let A ← annLG R N l o G
  leafR (Root.SelN.of (qOf N) l) (BinSel.fmB R l A)
    (BinSel.callGB R rkI plI N l (BinSel.famB l A))

end Gen

section GenVal

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The description of a batch expands to the selection circuit of its programs**: the
batch at the offset `G` on the label width `l + 1` expands to `Algo.X.selL N (l + 1)` of the
programs `o (G + progIdx y)`, numbered by the ranks of its wires. -/
theorem leafG_val (N l : ℕ) (o : Algo.Out N) (G : ℕ)
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT) :
    Prg.circ LRule.sem (leafG R rkI plI N l o G).val =
      (Algo.X.selL N (l + 1) fun y => o (G + Block.progIdx y)).map
        fun u => ((Rk.rk u : Fin (Rk.card (PS (l + 1) (Algo.X.RX N) ⊕
          Fin (Algo.X.t0X N (l + 1))))) : ℕ) := by
  set o' : Algo.Out N := fun j => o (G + j) with ho'
  have hd := Dsc.rep_rootF (walshFam (Algo.X.lN N)) (P := plan (Algo.X.lN N)) (Algo.hlN N)
    (l + 1) (fun y => o' (Block.progIdx y)) (GX.xsRX (BinSel.annLB R N l o').val)
    (BinSel.xsRX_annLB_spec N l hR o')
  have hcG := CallX.describes_genCallX (plan (Algo.X.lN N)) (Algo.hlN N)
    (top_plan (Algo.hlN N)) (GX.FamN N)
    (fun d desc => Dsc.Rep (walshFam (Algo.X.lN N)) (plan (Algo.X.lN N)) (Algo.hlN N) d desc)
    (fun _ _ _ d => Dsc.leafDR _ d) rkI plI
    (fun h Lr Lc Li d => Dsc.idsOf (walshFam (Algo.X.lN N)) R h Lr Lc Li d)
    (Dsc.childF (walshFam (Algo.X.lN N)) R)
    (fun _ _ _ desc d hd' r c i a k => Dsc.leafDR_val _ (Algo.hlN N) d desc hd' r c i a k)
    hrk hpl
    (fun h Lr Lc Li desc d hd' => Dsc.idsOf_OK (Algo.hlN N) hR h Lr Lc Li d desc hd')
    (fun h Lr Lc Li desc d i hd' => Dsc.rep_childF _ (Algo.hlN N) hR h Lr Lc Li d desc hd' i)
    (kk (Algo.X.lN N) + 1) le_rfl _ _ 0 _ _ hd
  have e : (leafG R rkI plI N l o G).val = (leafR (Root.SelN.of (qOf N) l)
      (BinSel.fmB R l (BinSel.annLB R N l o').val)
      (BinSel.callGB R rkI plI N l (BinSel.famB l (BinSel.annLB R N l o').val))).val := by
    simp only [leafG, val_bind]
    rw [annLG_val]
  rw [e]
  exact leafR_val (qOf N) (Algo.hlN N) l _ _
    (fun a b i j => Dsc.rootFR_val (Algo.hlN N) hR (kk (Algo.X.lN N)) _ _ _ _ hd a b i j) _ hcG

end GenVal

/-! ### The vertices of the tree -/

/-- The masking by the top label bit, numbered: `m_j ⊕= μ_j ∧ top` for the mode bits `a`, `b`,
the top label bit `c` and the masked mode bits `d`, `e`. -/
def mk1 (a b c d e : ℕ) : List (Gate ℕ) := [Gate.toffoli a c d, Gate.toffoli b c e]

/-- The masking by the complement of the top label bit, numbered. -/
def mk0 (a b c d e : ℕ) : List (Gate ℕ) := [Gate.x c] ++ mk1 a b c d e ++ [Gate.x c]

lemma mk1_congr {a b c d e a' b' c' d' e' : ℕ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
    (h₄ : d = d') (h₅ : e = e') : mk1 a b c d e = mk1 a' b' c' d' e' := by
  subst h₁ h₂ h₃ h₄ h₅
  rfl

lemma mk0_congr {a b c d e a' b' c' d' e' : ℕ} (h₁ : a = a') (h₂ : b = b') (h₃ : c = c')
    (h₄ : d = d') (h₅ : e = e') : mk0 a b c d e = mk0 a' b' c' d' e' := by
  subst h₁ h₂ h₃ h₄ h₅
  rfl

/-- The masks of the doubled selection with their wires numbered. -/
lemma map_mask1 {L : ℕ} {R : Type} (f : QS L R → ℕ) :
    (mask1 : List (Gate (QS L R))).map (Gate.map f) =
      mk1 (f (qmu 0)) (f (qmu 1)) (f qtop) (f (qm 0)) (f (qm 1)) := rfl

lemma map_mask0 {L : ℕ} {R : Type} (f : QS L R → ℕ) :
    (mask0 : List (Gate (QS L R))).map (Gate.map f) =
      mk0 (f (qmu 0)) (f (qmu 1)) (f qtop) (f (qm 0)) (f (qm 1)) := rfl

/-- **The description of a vertex at depth `J + 1`** from the descriptions of its halves: the
masks numbered by the level of the vertex (mode bits `nl + 3 J`, `nl + 3 J + 1`, top label bit
`nl + 3 J + 2`, masked mode bits `0`, `1` at the lowest level, `nl + 3 (J − 1) + c` above). -/
def nodeR (nl J : ℕ) (c₀ c₁ : Prg LRule ℕ) : Cnt (Prg LRule ℕ) := do
  let j₃ ← mulC 3 J
  let m₀ ← addN nl j₃
  let m₁ ← addN m₀ 1
  let tp ← addN m₀ 2
  let z ← ltC J 1
  let q₀ ← if z then pure 0 else subC m₀ 3
  let q₁ ← if z then pure 1 else subC m₀ 2
  let g₀ ← Amp.gatesN (mk0 m₀ m₁ tp q₀ q₁)
  let g₂ ← Amp.gatesN (mk0 m₀ m₁ tp q₀ q₁ ++ mk1 m₀ m₁ tp q₀ q₁)
  let g₁ ← Amp.gatesN (mk1 m₀ m₁ tp q₀ q₁)
  let s₄ ← Amp.seqN c₁ g₁
  let s₃ ← Amp.seqN g₂ s₄
  let s₂ ← Amp.seqN c₀ s₃
  Amp.seqN g₀ s₂

/-- The number of a masked mode bit of a vertex at depth `J + 1`. -/
def qmN (nl J c : ℕ) : ℕ := if J < 1 then c else nl + 3 * J - 3 + c

lemma nodeR_val (nl J : ℕ) (c₀ c₁ : Prg LRule ℕ) :
    (nodeR nl J c₀ c₁).val =
      Prg.seq (Prg.gates (mk0 (nl + 3 * J) (nl + 3 * J + 1) (nl + 3 * J + 2) (qmN nl J 0)
          (qmN nl J 1)))
        (Prg.seq c₀ (Prg.seq (Prg.gates (mk0 (nl + 3 * J) (nl + 3 * J + 1) (nl + 3 * J + 2)
            (qmN nl J 0) (qmN nl J 1) ++ mk1 (nl + 3 * J) (nl + 3 * J + 1) (nl + 3 * J + 2)
            (qmN nl J 0) (qmN nl J 1)))
          (Prg.seq c₁ (Prg.gates (mk1 (nl + 3 * J) (nl + 3 * J + 1) (nl + 3 * J + 2)
            (qmN nl J 0) (qmN nl J 1)))))) := by
  by_cases h : J < 1
  · simp only [nodeR, qmN, val_bind, mulC_val, addN_val, ltC_val, h, decide_true, if_true,
      val_pure, Amp.gatesN_val, Amp.seqN_val]
  · simp only [nodeR, qmN, val_bind, mulC_val, addN_val, ltC_val, subC_val, h, decide_false,
      Bool.false_eq_true, if_false, Amp.gatesN_val, Amp.seqN_val]
    have e0 : nl + 3 * J - 3 = nl + 3 * J - 3 + 0 := rfl
    have e1 : nl + 3 * J - 2 = nl + 3 * J - 3 + 1 := by omega
    rw [← e0, e1]

/-! ### The tree -/

/-- **The description of the batch tree** of depth `J` over `L` label bits at the offset `G`:
the description `lf G` of the batch at the offset `G` for `J = 0`; otherwise the vertex
(`nodeR`) of the trees of depth `J` over `L − 1` label bits at the offsets `G` and
`G + 2^{L−1}`. -/
def treeR (lf : ℕ → Cnt (Prg LRule ℕ)) (nl : ℕ) : ℕ → ℕ → ℕ → Cnt (Prg LRule ℕ)
  | 0, _, G => lf G
  | J + 1, L, G => do
    let L' ← subC L 1
    let P ← pow2C L'
    let G' ← addN G P
    let c₀ ← treeR lf nl J L' G
    let c₁ ← treeR lf nl J L' G'
    nodeR nl J c₀ c₁

section TreeVal

variable {N : ℕ}

/-- **The description of the batch tree expands to the batch tree** of the programs
`xs (G + progIdx y)`, numbered by `nuB`, if the description of every batch (label width
`lb + 1`) expands to the selection circuit of its programs numbered by its ranks. -/
theorem treeR_val (lf : ℕ → Cnt (Prg LRule ℕ)) (nl lb : ℕ) (xs : ℕ → KX.Desc (Fin (qOf N)))
    (hleaf : ∀ G, Prg.circ LRule.sem (lf G).val =
      (Algo.X.selL N (lb + 1) fun y => xs (G + Block.progIdx y)).map
        fun u => ((Rk.rk u : Fin (Rk.card (PS (lb + 1) (Algo.X.RX N) ⊕
          Fin (Algo.X.t0X N (lb + 1))))) : ℕ)) :
    ∀ (J l G : ℕ), lb + 1 + J = l + 1 →
      Prg.circ LRule.sem (treeR lf nl J (l + 1) G).val =
        (bsel (Algo.X.t0X N) (Algo.X.selL N) J (l + 1)
          fun y => xs (G + Block.progIdx y)).map
          (nuB nl (Rk.card (Algo.X.RX N)) J (l + 1))
  | 0, l, G, h => by
    have e : l = lb := by omega
    subst e
    have e₁ : treeR lf nl 0 (l + 1) G = lf G := rfl
    rw [e₁, hleaf G, bsel_zero]
    congr 1
    funext u
    exact (nuB_zero nl (l + 1) u).symm
  | J + 1, l, G, h => by
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have ih₀ := treeR_val lf nl lb xs hleaf J l' G (by omega)
    have ih₁ := treeR_val lf nl lb xs hleaf J l' (G + 2 ^ (l' + 1)) (by omega)
    have e₀ : (fun y : Bits (Fin (l' + 1)) =>
        xs (G + Block.progIdx (k := l' + 1) (Fin.snoc (α := fun _ => Bool) y false))) =
        fun y => xs (G + Block.progIdx y) := by
      funext y
      rw [progIdx_snoc]
      simp
    have e₁ : (fun y : Bits (Fin (l' + 1)) =>
        xs (G + Block.progIdx (k := l' + 1) (Fin.snoc (α := fun _ => Bool) y true))) =
        fun y => xs (G + 2 ^ (l' + 1) + Block.progIdx y) := by
      funext y
      rw [progIdx_snoc]
      simp only [if_true]
      congr 1
      omega
    rw [← e₀] at ih₀
    rw [← e₁] at ih₁
    -- the description of the vertex
    have hv : (treeR lf nl (J + 1) (l' + 1 + 1) G).val = (nodeR nl J
        (treeR lf nl J (l' + 1) G).val (treeR lf nl J (l' + 1) (G + 2 ^ (l' + 1))).val).val := by
      simp only [treeR, val_bind, subC_val, pow2C_val, addN_val, Nat.add_sub_cancel]
    rw [hv, nodeR_val, map_bsel_succ]
    simp only [Amp.circ_seq, Amp.circ_gates]
    rw [ih₀, ih₁]
    have hqm : ∀ j : Fin 2, qmN nl J j = nuB nl (Rk.card (Algo.X.RX N)) (J + 1) (l' + 1 + 1)
        (Sum.map id finSumFinEquiv (iM (t := tL (Algo.X.t0X N) J (l' + 1))
          (qm (L := l' + 1) (R := Algo.X.RX N) j))) := fun j => by
      rw [nuB_mask_qm nl _ J (l' + 1) j, qmN]
      by_cases hJ : J = 0
      · rw [if_pos hJ, if_pos (by omega)]
      · rw [if_neg hJ, if_neg (by omega)]
        omega
    have h₀ := (nuB_mask_mu (R := Algo.X.RX N) (t := tL (Algo.X.t0X N) J (l' + 1)) nl
      (Rk.card (Algo.X.RX N)) J (l' + 1) 0).symm
    have h₁ := (nuB_mask_mu (R := Algo.X.RX N) (t := tL (Algo.X.t0X N) J (l' + 1)) nl
      (Rk.card (Algo.X.RX N)) J (l' + 1) 1).symm
    have h₂ := (nuB_mask_top (R := Algo.X.RX N) (t := tL (Algo.X.t0X N) J (l' + 1)) nl
      (Rk.card (Algo.X.RX N)) J (l' + 1) (by omega)).symm
    have h₃ := hqm 0
    have h₄ := hqm 1
    refine congrArg₂ Circ.seq ?_ (congrArg₂ Circ.seq ?_ (congrArg₂ Circ.seq ?_
      (congrArg₂ Circ.seq ?_ ?_)))
    · rw [Circ.map_ofList, map_mask0]
      exact congrArg Circ.ofList (mk0_congr h₀ h₁ h₂ h₃ h₄)
    · congr 1
      funext v
      exact (nuB_child nl _ J (l' + 1) v).symm
    · rw [Circ.map_ofList, List.map_append, map_mask0, map_mask1]
      exact congrArg Circ.ofList (congrArg₂ (· ++ ·) (mk0_congr h₀ h₁ h₂ h₃ h₄)
        (mk1_congr h₀ h₁ h₂ h₃ h₄))
    · congr 1
      funext v
      exact (nuB_child nl _ J (l' + 1) v).symm
    · rw [Circ.map_ofList, map_mask1]
      exact congrArg Circ.ofList (mk1_congr h₀ h₁ h₂ h₃ h₄)

end TreeVal

/-! ### The circuit -/

/-- **The number of the wires of a batch** at the dimension `N` and the precision `p`:
`2 + b + q + w + t₀` (modes, label, data and work, temporaries). -/
noncomputable def nlX (N p : ℕ) : ℕ :=
  2 + bOf N p + (qOf N + Algo.wN KX N) + Algo.X.t0X N (bOf N p)

/-- The batch width is positive. -/
lemma one_le_bOf (N p : ℕ) : 1 ≤ bOf N p := by
  unfold bOf qOf
  have : 4095 ≤ max 4095 (Nat.clog 2 N) := le_max_left _ _
  omega

/-- **The numbering of the wires of the amplified word of the batched circuit** (`θf`). -/
noncomputable def numBat (N p : ℕ)
    (v : Amp.GW (Fin (qOf N)) (Algo.wN KX N) (kOf p) (Algo.X.tBat N p)) : ℕ :=
  θf (qOf N) (Algo.wN KX N) (kOf p) (bOf N p) (Algo.X.jOf N p) (Algo.X.tBat N p) (nlX N p)
    ((Rk.rk v : Fin (Rk.card (Amp.GW (Fin (qOf N)) (Algo.wN KX N) (kOf p)
      (Algo.X.tBat N p)))) : ℕ)

/-- **The numbering of the amplified word of the batched circuit is injective.** -/
theorem numBat_injective (N p : ℕ) : Function.Injective (numBat N p) := by
  intro v v' h
  have hb := one_le_bOf N p
  have hk := Algo.X.bOf_add_jOf N p
  have h' := θf_injective hb hk (Algo.X.tBat_eq N p) rfl h
  exact Rk.rk_injective (Fin.ext h')

section Main

variable (R : Dsc.PlanR) (rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk) (plI : ℕ → InvG.IPl)

/-- **The description of the circuit of Proposition E.1** for the programs `o` returned by the
trial: the batch tree of depth `jOf N p` over the label width `kOf p + 1`, with the batches of
the label width `b = bOf N p` at the offsets `G = 2^b g`, inside the amplified word with the
numbering `θR`. -/
noncomputable def genT (N p : ℕ) (o : Algo.Out N) : Cnt (Prg LRule ℕ) := do
  let d ← treeR (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (Algo.X.jOf N p) (kOf p + 1) 0
  Amp.ampR (qOf N) (Algo.wN KX N) (kOf p) (Algo.X.tBat N p)
    (θR (qOf N) (Algo.wN KX N) (kOf p) (bOf N p) (Algo.X.jOf N p) (Algo.X.tBat N p) (nlX N p)) d

end Main

section MainVal

variable {R : Dsc.PlanR} {rkI : ℕ → ℕ → ℕ → ℕ → InvG.IRk} {plI : ℕ → InvG.IPl}

/-- **The description of the circuit of Proposition E.1 expands to the amplified word of the
batched selection** of the programs `o`, with its wires numbered by `numBat`. -/
theorem genT_val (N p : ℕ) (o : Algo.Out N)
    (hR : R.OK (plan (Algo.X.lN N)))
    (hrk : ∀ (h : ℕ) (hh : h ≤ kk (Algo.X.lN N)) (Lr Lc Li : ℕ),
      (rkI h Lr Lc Li).OK (plan (Algo.X.lN N)) (Algo.hlN N) h hh Lr Lc Li
        (ScX (plan (Algo.X.lN N)) h Lr Lc (Lch (plan (Algo.X.lN N)) h Li)))
    (hpl : ∀ (h : ℕ) (hT : h ≤ (plan (Algo.X.lN N)).top), (plI h).OK (plan (Algo.X.lN N)) h hT) :
    Prg.circ LRule.sem (genT R rkI plI N p o).val =
      (Amp.cAmp (Algo.X.batX N p o)).map (numBat N p) := by
  have hb := one_le_bOf N p
  have hk := Algo.X.bOf_add_jOf N p
  have htree := treeR_val (leafG R rkI plI N (bOf N p - 1) o) (nlX N p) (bOf N p - 1) o
    (fun G => leafG_val N (bOf N p - 1) o G hR hrk hpl)
    (Algo.X.jOf N p) (kOf p) 0 (by omega)
  have hfam : (fun y : Bits (Fin (kOf p + 1)) => o (0 + Block.progIdx y)) =
      fun y => o (Block.progIdx y) := by
    funext y
    rw [Nat.zero_add]
  rw [hfam] at htree
  have hsel : ((Algo.X.batX N p o).map Amp.fSel).map (numBat N p) =
      (Algo.X.batX N p o).map (nuB (nlX N p) (Rk.card (Algo.X.RX N)) (Algo.X.jOf N p)
        (kOf p + 1)) := by
    rw [Circ.map_map]
    congr 1
    funext u
    exact θf_fSel hb hk u
  simp only [genT, val_bind]
  exact Amp.ampR_val LRule.sem (numBat N p) _ (fun v => θR_val _ _ _ _ _ _ _ _) _ _
    (htree.trans hsel.symm)

end MainVal

end BatchD

end Gen

end Graded
