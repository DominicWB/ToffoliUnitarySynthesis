import GradedSynthesis.Round.Core
import GradedSynthesis.Micro.LeafCode

/-!
# Finite programs from basis seeds and leaf strings

For the layout of the schedule at `l` (`l ≥ 4095` data qubits):

* `SeedFamily l`: at every internal height `h + 1` a finite set of seeds (`r h` bits) and one
  unitary **word on the node's data wires** `DW (h+1) = FW ⊕ DW h` (block bits, then child wires)
  per seed.
* `Tr F Lf h`: descriptions of a subtree of height `h` with leaf data `Lf`; an internal node
  stores two seeds (output and input basis) and the descriptions of its cells. `STree F h`
  (no leaf data) is the tree of seeds chosen by the compiler; `FDesc F h` stores at each leaf
  the leaf string of `KL l = 21 b²` bits. Both are finite types.
* `nodeT`, `basesT`: the bases of a node are the data-index transports (`Prog.toIx`) of the seeded
  words; the colouring comes from the public schedule (`grpL`). Undoing `toIx` recovers the
  physical words (`toIx_symm_nodeT`).
* `genD S A ω`: the description generated from a tree of seeds, the prescribed root target and a
  leaf draw (the leaf strings are the leaf codes `Micro.encLB 7` of the rounded coefficients).
* `decU x`: **the unitary decoded from a description** on the full persistent space
  `WW4 ⊕ DW`: the decoded leaf operators `Micro.csemLB 7` and the four-scale nodes
  `Prog.nodeG4` with the seeded words. It is unitary for **every** description
  (`decU_mem_unitaryGroup`), whatever its leaf strings.
* `decU_genD`: **decoding a generated description gives `Round.progU4`** on the full persistent
  space, for every draw whose leaf codes fit their `21 b²` bits (`LenOK`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth

/-- A finite family of basis words at every internal height of the layout at `l`: seeds of
`r h` bits and one unitary word per seed on the node's data wires. -/
structure SeedFamily (l : ℕ) where
  r : ℕ → ℕ
  V : ∀ h, Bits (Fin (r h)) → Op (DW (bexp l) (hcL l) (jcL l) (h + 1))
  V_mem : ∀ h s, V h s ∈ unitaryGroup (Bits (DW (bexp l) (hcL l) (jcL l) (h + 1))) ℂ

/-- The length of a leaf string: `21 b²` bits. -/
def KL (l : ℕ) : ℕ := 21 * (2 ^ bexp l) ^ 2

variable {l : ℕ}

section Desc

variable (F : SeedFamily l)

/-- A pair of seeds at height `h + 1`: output and input basis. -/
abbrev SeedPair (h : ℕ) : Type := Bits (Fin (F.r h)) × Bits (Fin (F.r h))

/-- Descriptions of a subtree of height `h` with leaf data `Lf`. -/
abbrev Tr (Lf : Type) : ℕ → Type
  | 0 => Lf
  | h + 1 => SeedPair F h × (Cell (shp l) h → Tr Lf h)

/-- `Fintype` instance for the descriptions. -/
@[reducible] def Tr.instFintype (Lf : Type) [Fintype Lf] : (h : ℕ) → Fintype (Tr F Lf h)
  | 0 => inferInstanceAs (Fintype Lf)
  | h + 1 =>
    letI := Tr.instFintype Lf h
    inferInstanceAs (Fintype (SeedPair F h × (Cell (shp l) h → Tr F Lf h)))

instance (Lf : Type) [Fintype Lf] (h : ℕ) : Fintype (Tr F Lf h) := Tr.instFintype F Lf h

/-- The trees of seeds chosen by the compiler. -/
abbrev STree (h : ℕ) : Type := Tr F Unit h

/-- **The finite program descriptions**: seeds at internal nodes, leaf strings at leaves. -/
abbrev FDesc (h : ℕ) : Type := Tr F (Bits (Fin (KL l))) h

/-- The seeds of a description. -/
def seedsOf {Lf : Type} : (h : ℕ) → Tr F Lf h → STree F h
  | 0, _ => ()
  | h + 1, x => (x.1, fun c => seedsOf h (x.2 c))

end Desc

section Bases

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- The node of a seed pair: the transported seeded words and the public colouring. -/
noncomputable def nodeT {h : ℕ} (sd : SeedPair F h) : Node (shp l) (cbS l) h :=
  ⟨toIx (enc0L l) (encBL hl) (h + 1) (F.V h sd.1), toIx (enc0L l) (encBL hl) (h + 1) (F.V h sd.2),
    Sec2.nodeCol (grpL hl h)⟩

/-- **Undoing `toIx` recovers the physical words.** -/
lemma toIx_symm_nodeT {h : ℕ} (sd : SeedPair F h) :
    (toIx (enc0L l) (encBL hl) (h + 1)).symm (nodeT hl sd).V = F.V h sd.1 ∧
      (toIx (enc0L l) (encBL hl) (h + 1)).symm (nodeT hl sd).W = F.V h sd.2 := by
  simp [nodeT]

/-- The bases of a description. -/
noncomputable def basesT {Lf : Type} : (h : ℕ) → Tr F Lf h → Bases (shp l) (cbS l) h
  | 0, _ => ()
  | h + 1, x => (nodeT hl x.1, fun c => basesT h (x.2 c))

lemma toIx_unitary' {k : ℕ} {M : Op (DW (bexp l) (hcL l) (jcL l) k)}
    (hM : M ∈ unitaryGroup (Bits (DW (bexp l) (hcL l) (jcL l) k)) ℂ) :
    toIx (enc0L l) (encBL hl) k M ∈ unitaryGroup (Ix (shp l) k) ℂ := by
  show Matrix.reindex (encI (enc0L l) (encBL hl) k) (encI (enc0L l) (encBL hl) k) M ∈ _
  exact reindex_unitary _ hM

/-- The bases of a description are unitary. -/
lemma uni_basesT {Lf : Type} : ∀ (h : ℕ) (x : Tr F Lf h), Uni h (basesT hl h x)
  | 0, _ => trivial
  | h + 1, x => ⟨toIx_unitary' hl (F.V_mem h x.1.1), toIx_unitary' hl (F.V_mem h x.1.2),
      fun c => uni_basesT h (x.2 c)⟩

/-- The colourings of a description are those of the public schedule. -/
lemma colOK_basesT {Lf : Type} : ∀ (h : ℕ) (x : Tr F Lf h), ColOK (grpL hl) h (basesT hl h x)
  | 0, _ => trivial
  | h + 1, x => ⟨rfl, fun c => colOK_basesT h (x.2 c)⟩

end Bases

section Gen

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- **The description generated** from a tree of seeds, the prescribed target and a leaf draw on
the grid `g`: the leaf strings are the leaf codes of the rounded coefficients. -/
noncomputable def genD (g : ℝ) : (h : ℕ) → STree F h → Mat (shp l) h → Om (shp l) h → FDesc F h
  | 0, _, A, ω => Micro.encLB 7 (bexp l) (KL l) (nqG (enc0L l) g A ω)
  | h + 1, S, A, ω => (S.1, fun c => genD g h (S.2 c) (tgt (alS l) (nodeT hl S.1) A c) (ω c))

lemma seedsOf_genD (g : ℝ) : ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h) (ω : Om (shp l) h),
    seedsOf F h (genD hl g h S A ω) = S
  | 0, _, _, _ => rfl
  | h + 1, S, A, ω => by
    show (S.1, fun c => seedsOf F h (genD hl g h (S.2 c) _ (ω c))) = S
    congr 1
    funext c
    exact seedsOf_genD g h _ _ _

/-- Every leaf code of the draw fits into `KL l` bits. -/
def LenOK (g : ℝ) : (h : ℕ) → STree F h → Mat (shp l) h → Om (shp l) h → Prop
  | 0, _, A, ω => (Micro.encListB 7 (bexp l) (nqG (enc0L l) g A ω)).length ≤ KL l
  | h + 1, S, A, ω => ∀ c, LenOK g h (S.2 c) (tgt (alS l) (nodeT hl S.1) A c) (ω c)

lemma basesT_seeds {Lf : Type} : ∀ (h : ℕ) (x : Tr F Lf h),
    basesT hl h (seedsOf F h x) = basesT hl h x
  | 0, _ => rfl
  | h + 1, x => by
    show (nodeT hl x.1, fun c => basesT hl h (seedsOf F h (x.2 c))) = (nodeT hl x.1, _)
    congr 1
    funext c
    exact basesT_seeds h (x.2 c)

end Gen

section Decode

variable {F : SeedFamily l} (hl : 4095 ≤ l)

/-- **The unitary decoded from a description** on the full persistent space: decoded leaf
operators and four-scale nodes with the seeded words. -/
noncomputable def decU : (h : ℕ) → FDesc F h →
    Op (WW4 (gridExp l) (hcL l) (jcL l) h ⊕ DW (bexp l) (hcL l) (jcL l) h)
  | 0, x => Micro.csemLB 7 (bexp l) (gridExp l) (KL l) x
  | h + 1, x => liftOp (eN4 h) (nodeG4
      (fun p r => decU h (x.2 (encBL hl h p, encBL hl h r))) (F.V h x.1.1) (F.V h x.1.2))

/-- **Every description decodes to a unitary on the whole persistent space.** -/
theorem decU_mem_unitaryGroup : ∀ (h : ℕ) (x : FDesc F h),
    decU hl h x ∈ Matrix.unitaryGroup _ ℂ
  | 0, x => Micro.csemLB_mem_unitaryGroup 7 (bexp l) (gridExp l) (KL l) x
  | h + 1, x => by
    unfold decU
    apply liftOp_mem_unitaryGroup (eN4 h).injective
    exact nodeG4_mem_unitaryGroup (fun p r => decU_mem_unitaryGroup h _) (F.V_mem h _)
      (F.V_mem h _)

/-- For `l ≥ 4095`, **decoding a generated description gives the program unitary `Round.progU4`** on the full
persistent space, for every draw whose leaf codes fit. -/
theorem decU_genD (g : ℝ) : ∀ (h : ℕ) (S : STree F h) (A : Mat (shp l) h) (ω : Om (shp l) h),
    LenOK hl g h S A ω →
      decU hl h (genD hl g h S A ω) =
        progU4 (m := gridExp l) (enc0L l) (encBL hl) g (alS l) h (basesT hl h S) A ω
  | 0, _, A, ω, hL => by
    show Micro.csemLB 7 (bexp l) (gridExp l) (KL l)
      (Micro.encLB 7 (bexp l) (KL l) (nqG (enc0L l) g A ω)) = leafU (nqG (enc0L l) g A ω)
    exact Micro.csemLB_encLB 7 (bexp l) (gridExp l) (KL l) _ hL
  | h + 1, S, A, ω, hL => by
    show liftOp (eN4 h) (nodeG4 (fun p r => decU hl h (genD hl g h
        (S.2 (encBL hl h p, encBL hl h r))
        (tgt (alS l) (nodeT hl S.1) A (encBL hl h p, encBL hl h r))
        (ω (encBL hl h p, encBL hl h r))))
        (F.V h S.1.1) (F.V h S.1.2)) =
      liftOp (eN4 h) (nodeG4
        (fun p r => progU4 (m := gridExp l) (enc0L l) (encBL hl) g (alS l) h
          (basesT hl h (S.2 (encBL hl h p, encBL hl h r)))
          (tgt (alS l) (nodeT hl S.1) A (encBL hl h p, encBL hl h r))
          (ω (encBL hl h p, encBL hl h r)))
        ((toIx (enc0L l) (encBL hl) (h + 1)).symm (nodeT hl S.1).V)
        ((toIx (enc0L l) (encBL hl) (h + 1)).symm (nodeT hl S.1).W))
    rw [(toIx_symm_nodeT hl S.1).1, (toIx_symm_nodeT hl S.1).2]
    congr 2
    funext p r
    exact decU_genD g h _ _ _ (hL _)

end Decode

end Round

end Graded
