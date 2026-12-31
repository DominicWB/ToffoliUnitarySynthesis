import GradedSynthesis.Closures.BitMachine.Select.RootGrid
import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.AreaBound
import GradedSynthesis.Closures.BitMachine.Select.WorkBounds
import GradedSynthesis.Closures.BitMachine.Select.Asymptotics
import GradedSynthesis.Closures.BitMachine.Select.ElemLevel
import GradedSynthesis.Closures.BitMachine.Select.LeafLevel
import GradedSynthesis.Closures.BitMachine.Select.PackedLevel
import GradedSynthesis.Semantics.Decoder
import GradedSynthesis.Round.FinCore
import GradedSynthesis.Round.Work

/-!
# Root coherent selection wrapper and full height induction

Constructs the root-level coherent selection circuit `rootSelectOfLevel` from any family of
top-level `ElemLevel` circuits at height `Depth.kk l + 1` with uniform six-counter cost bounds,
then completes the height induction from `elemLevel_one` (`LeafLevel`) and `elemLevel_succ`
(`PackedLevel`) to establish `select_of_coherentSeedFam`:

1. Splits `Fin L ≃ Fin Lr ⊕ Fin Lc` with `Lr := (L + 1) / 2`, `Lc := L / 2`, and wires
   `D ⊕ Fin (Round.concWork l)` to `PW l (kk l + 1)` via `(Round.eIface D hl).symm`.
2. Sequences directly-`Elem` stages:
   `modeConvG` → `Circ.decoder Lr` + `Circ.decoder Lc` → `3 * nTr0` sequential `rootGridPrep`
   calls (sharing a single `(ba, bb, acc)` scratch bank) → `(Circ.decoder Lc).reverse` →
   `(root hl).build Lr Lc 0 P_root W_root` → `(Circ.decoder Lr).reverse` + `modeConvG.reverse`.
3. Bridges `RecordsAre` to `Implements` via `implements_of_recordsAre` and
   `validWeights_teleWeights`, matching `modeSelect fun y => Round.finUnit CSF.fam (xs y)`.
4. Discharges all three `Round.SelectWith` resource inequalities uniformly via
   `ScheduleBanks.wDepth_zero_le`, `Round.concWork_le`, and `discharge_three_bounds`.
5. Inducts `elemLevel_upto` from height `1` to `Depth.kk l + 1`, bounds all six `LevelCost`
   counters uniformly across all `4095 ≤ l` via `WorkBounds.{sum_B_le, routing_cnot_sum_le,
   routing_M_sum_le, E_succ_poly_le, indVol_le}`, and proves `select_of_coherentSeedFam`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 8192

namespace Graded

namespace Prop21

/-! ### Part 1: Root wire layout and elementary helpers -/

section RootLayout

/-- Persistent wire type of the root selection interface for data wires `D`, dimension exponent `l`,
and `L` label bits (no `[Fintype D]` needed in wire definitions). -/
abbrev RootPersW (D : Type) (l L : ℕ) : Type :=
  Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (Round.concWork l)))

/-- Persistent wire type specialized to `l = Fintype.card D`. -/
abbrev RootPers (D : Type) [Fintype D] (L : ℕ) : Type :=
  RootPersW D (Fintype.card D) L

/-- Balanced temporary wire layout for the root selection circuit:
* `.inl (.inl (.inl ()))`: `adj`
* `.inl (.inl (.inr (.inl ())))`: `en`
* `.inl (.inl (.inr (.inr ())))`: `acc` (shared DFS accumulator for `rootGridPrep`)
* `.inl (.inr (.inl r))`: `er r` (row one-hot indicators, also retained as `gIn`)
* `.inl (.inr (.inr c))`: `ec c` (column one-hot indicators, uncomputed before level call)
* `.inr (.inl (.inl p))`: `ba p` (shared row copy bank for `rootGridPrep`)
* `.inr (.inl (.inr q))`: `bb q` (shared column copy bank for `rootGridPrep`)
* `.inr (.inr (.inl (i, d, β)))`: `res i d β` (`3 * nTr0` root pending phase states)
* `.inr (.inr (.inr s))`: `levScr s` (clean scratch for the top-level `ElemLevel` circuit) -/
abbrev RootTmp (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) (Lr Lc scrRoot : ℕ) : Type :=
  ((Unit ⊕ Unit ⊕ Unit) ⊕ (Bits (Fin Lr) ⊕ Bits (Fin Lc))) ⊕
  (((Bits (Fin Lr) × Fin (wLevH SB.bank hl (Depth.kk l + 1))) ⊕
    (Bits (Fin Lc) × Fin (wLevH SB.bank hl (Depth.kk l + 1)))) ⊕
   ((Fin (nTrH hl (Depth.kk l + 1)) × Fin 3 ×
      Fin (wLevH SB.bank hl (Depth.kk l + 1) + wLevH SB.bank hl (Depth.kk l + 1))) ⊕
    Fin scrRoot))

/-- Full structured wire type before flattening temporaries to `Fin t`. -/
abbrev RootWire (SB : ScheduleBanks) (D : Type) {l : ℕ} (hl : 4095 ≤ l)
    (L Lr Lc scrRoot : ℕ) : Type :=
  RootPersW D l L ⊕ RootTmp SB hl Lr Lc scrRoot

/-- Wire compatibility for flattening structured temporary wires `T` along an equivalence `T ≃ T'`. -/
lemma wc_rootTemps {P T T' : Type} (e : T ≃ T') :
    WireCompat (Sum.map id e : P ⊕ T → P ⊕ T') Sum.inl Sum.inl id where
  inj_f := Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := Function.injective_id
  comm := fun _ => rfl
  temp := by
    rintro (p | t) hp
    · exact absurd ⟨p, rfl⟩ hp
    · rintro ⟨p', hp'⟩; cases hp'

/-- Transport `Implements` across an equivalence on the temporary wire type. -/
lemma implements_map_rootTemps {P T T' : Type} [Fintype P] [DecidableEq P]
    [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (e : T ≃ T') {c : Circ (P ⊕ T)} {V : Op P}
    (hc : Implements c (cleanEmb P T) V) :
    Implements (c.map (Sum.map id e)) (cleanEmb P T') V := by
  rw [cleanEmb_eq] at hc ⊢
  have h := hc.map (wc_rootTemps e)
  rwa [liftOp_id] at h

/-- Classical gate lists invert on the left under `List.reverse`. -/
lemma listOp_reverse_mul_classical {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 := by
  rw [Circ.listOp_classical _ (Circ.classical_reverse hcl),
    Circ.listOp_classical _ hcl, mono_mul_mono]
  have hfn : Circ.listFn gs.reverse ∘ Circ.listFn gs = id :=
    funext fun z => Circ.listFn_reverse_apply gs z
  rw [hfn]
  simpa only [mul_one] using (mono_id_one (α := Bits ι))

/-- Reversing a gate list preserves `Gate.Elem`. -/
private lemma root_elem_reverse {ι : Type*} {gs : List (Gate ι)} (h : ∀ g ∈ gs, g.Elem) :
    ∀ g ∈ gs.reverse, g.Elem := fun g hg => h g (List.mem_reverse.1 hg)

/-- `nTrH hl (kk l + 1) ≤ 2 ^ 78` uniformly for all `4095 ≤ l`. -/
lemma nTrH_root_le {l : ℕ} (hl : 4095 ≤ l) :
    nTrH hl (Depth.kk l + 1) ≤ 2 ^ 78 := by
  have hkk : 0 < Depth.kk l := Depth.one_le_kk hl
  have heq : nTrH hl (Depth.kk l + 1) = 2 ^ Depth.ff (Depth.uu l 0) := by
    unfold nTrH
    rw [Nat.sub_self, nTrDepth_of_lt hkk]
  rw [heq]
  have hf : Depth.ff (Depth.uu l 0) ≤ 78 := by
    have := Depth.rr_zero (Depth.ratios hl).hi_zero
    omega
  exact Nat.pow_le_pow_right (by norm_num) hf

/-- `wLevH SB.bank hl (kk l + 1) = wDepth SB.bank hl 0`. -/
lemma wLevH_root_eq (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    wLevH SB.bank hl (Depth.kk l + 1) = wDepth SB.bank hl 0 := by
  simp [wLevH]

/-- Root pending-state width bound: `(wLevH SB.bank hl (kk l + 1) : ℝ) ≤ √C_A * 2^l`. -/
lemma wLevH_root_le (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    (wLevH SB.bank hl (Depth.kk l + 1) : ℝ) ≤ Real.sqrt SB.C_A * (2 : ℝ) ^ l := by
  rw [wLevH_root_eq]
  exact SB.wDepth_zero_le hl

/-- Split-label equivalence `Fin (Lr + Lc) ≃ Fin L` for `Lr = (L + 1) / 2`, `Lc = L / 2`. -/
def eRootLab (L : ℕ) : Fin ((L + 1) / 2 + L / 2) ≃ Fin L :=
  finCongr (by omega)

end RootLayout

/-! ### Part 2: Root wire accessors, `LevWires`, and stage circuits -/

section PureWires

variable {SB : ScheduleBanks} {D : Type} {l : ℕ} {hl : 4095 ≤ l} {L scrRoot : ℕ}

local notation "Lr0" => (L + 1) / 2
local notation "Lc0" => L / 2
local notation "w0" => wLevH SB.bank hl (Depth.kk l + 1)
local notation "nTr0" => nTrH hl (Depth.kk l + 1)
local notation "RW" => RootWire SB D hl L Lr0 Lc0 scrRoot

/-- Persistent mode wires `μ : Fin 2 → RW`. -/
def rwMu (b : Fin 2) : RW := .inl (.inl b)
/-- Persistent raw label wires `Fin L → RW`. -/
def rwLabRaw (i : Fin L) : RW := .inl (.inr (.inl i))
/-- Split label register `Fin (Lr + Lc) → RW`. -/
def rwLabRC (i : Fin (Lr0 + Lc0)) : RW := rwLabRaw (eRootLab L i)
/-- Row label register `Fin Lr → RW`. -/
def rwLabR (i : Fin Lr0) : RW := rwLabRC (Fin.castAdd Lc0 i)
/-- Column label register `Fin Lc → RW`. -/
def rwLabC (j : Fin Lc0) : RW := rwLabRC (Fin.natAdd Lr0 j)

/-- Temporary direction wire `adj`. -/
def rwAdj : RW := .inr (.inl (.inl (.inl ())))
/-- Temporary enable wire `en`. -/
def rwEn : RW := .inr (.inl (.inl (.inr (.inl ()))))
/-- Shared DFS accumulator `acc`. -/
def rwAcc : RW := .inr (.inl (.inl (.inr (.inr ()))))
/-- Row one-hot indicator register `er`. -/
def rwEr (r : Bits (Fin Lr0)) : RW := .inr (.inl (.inr (.inl r)))
/-- Column one-hot indicator register `ec`. -/
def rwEc (c : Bits (Fin Lc0)) : RW := .inr (.inl (.inr (.inr c)))
/-- Shared row copy bank `ba`. -/
def rwBa (p : Bits (Fin Lr0) × Fin w0) : RW := .inr (.inr (.inl (.inl p)))
/-- Shared column copy bank `bb`. -/
def rwBb (q : Bits (Fin Lc0) × Fin w0) : RW := .inr (.inr (.inl (.inr q)))
/-- Root pending phase-state registers `res`. -/
def rwRes (i : Fin nTr0) (d : Fin 3) (β : Fin (w0 + w0)) : RW :=
  .inr (.inr (.inr (.inl (i, d, β))))
/-- Level scratch register `levScr`. -/
def rwLevScr (s : Fin scrRoot) : RW := .inr (.inr (.inr (.inr s)))

lemma rwLabRC_injective : Function.Injective (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simp only [rwLabRC, rwLabRaw, Sum.inl.injEq, Sum.inr.injEq] at h
  exact (eRootLab L).injective h

lemma rwLabR_injective : Function.Injective (rwLabR (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) :=
  (rwLabRC_injective (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).comp
    (Fin.castAdd_injective Lr0 Lc0)

lemma rwLabC_injective : Function.Injective (rwLabC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) :=
  (rwLabRC_injective (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).comp
    (Fin.natAdd_injective Lc0 Lr0)

lemma rwLabR_ne_rwLabC (i : Fin Lr0) (j : Fin Lc0) :
    (rwLabR i : RW) ≠ rwLabC j := by
  intro h
  have h1 := rwLabRC_injective h
  have hval := congrArg Fin.val h1
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

lemma rwEr_injective : Function.Injective (rwEr (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simpa only [rwEr, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwEc_injective : Function.Injective (rwEc (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simpa only [rwEc, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwBa_injective : Function.Injective (rwBa (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simpa only [rwBa, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwBb_injective : Function.Injective (rwBb (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simpa only [rwBb, Sum.inr.injEq, Sum.inl.injEq] using h

lemma rwRes_injective (i₁ : Fin nTr0) (d₁ : Fin 3) (β₁ : Fin (w0 + w0))
    (i₂ : Fin nTr0) (d₂ : Fin 3) (β₂ : Fin (w0 + w0))
    (h : (rwRes i₁ d₁ β₁ : RW) = rwRes i₂ d₂ β₂) :
    i₁ = i₂ ∧ d₁ = d₂ ∧ β₁ = β₂ := by
  simpa only [rwRes, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] using h

end PureWires

section RootCircuit

variable {CSF : CoherentSeedFam} {SB : ScheduleBanks}
variable {D : Type} [Fintype D] [DecidableEq D]
variable {hl : 4095 ≤ Fintype.card D} {L scrRoot : ℕ}

local notation "lD" => Fintype.card D
local notation "Lr0" => (L + 1) / 2
local notation "Lc0" => L / 2
local notation "w0" => wLevH SB.bank hl (Depth.kk lD + 1)
local notation "nTr0" => nTrH hl (Depth.kk lD + 1)
local notation "RW" => RootWire SB D hl L Lr0 Lc0 scrRoot

/-- Persistent target wires mapped from `PW lD (kk lD + 1)` via `Round.eIface D hl`. -/
noncomputable def rwTarg (v : PW lD (Depth.kk lD + 1)) : RW :=
  .inl (.inr (.inr (Round.eIface D hl v)))

lemma rwTarg_injective : Function.Injective (rwTarg (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) := by
  intro a b h
  simp only [rwTarg, Sum.inl.injEq, Sum.inr.injEq] at h
  exact (Round.eIface D hl).injective h

/-- `LevWires` placement of the height-`(kk l + 1)` level circuit into `RW` with `Lin = 0`. -/
noncomputable def rootLevWires :
    LevWires hl SB.bank (Depth.kk lD + 1) Lr0 Lc0 0 scrRoot RW where
  e
    | .inl (.inl (.inl i)) => rwLabR i
    | .inl (.inl (.inr (.inl j))) => rwLabC j
    | .inl (.inl (.inr (.inr k))) => k.elim0
    | .inl (.inr (.inl p)) => rwEr p.1
    | .inl (.inr (.inr (.inl ()))) => rwAdj
    | .inl (.inr (.inr (.inr ()))) => rwEn
    | .inr (.inl v) => rwTarg v
    | .inr (.inr (.inl (i, d, β))) => rwRes i d β
    | .inr (.inr (.inr s)) => rwLevScr s
  inj := by
    rintro (((i₁ | j₁ | k₁) | p₁ | (⟨⟩ | ⟨⟩)) | (v₁ | ⟨i₁, d₁, β₁⟩ | s₁))
      (((i₂ | j₂ | k₂) | p₂ | (⟨⟩ | ⟨⟩)) | (v₂ | ⟨i₂, d₂, β₂⟩ | s₂)) h <;>
    first
    | exact k₁.elim0
    | exact k₂.elim0
    | rfl
    | (dsimp only at h; rw [rwLabR_injective h])
    | (dsimp only at h; exact absurd h (rwLabR_ne_rwLabC i₁ j₂))
    | (dsimp only at h; exact absurd h.symm (rwLabR_ne_rwLabC i₂ j₁))
    | (dsimp only at h; rw [rwLabC_injective h])
    | (dsimp only at h; have h1 := rwEr_injective h;
        have h2 : p₁.2 = p₂.2 := funext fun x => x.elim0; rw [Prod.ext h1 h2])
    | (dsimp only at h; rw [rwTarg_injective h])
    | (dsimp only at h; obtain ⟨rfl, rfl, rfl⟩ := rwRes_injective _ _ _ _ _ _ h; rfl)
    | (dsimp only at h; simp only [rwLevScr, Sum.inr.injEq] at h; subst h; rfl)
    | (dsimp only at h;
        simp [rwLabR, rwLabC, rwLabRC, rwLabRaw, rwEr, rwAdj, rwEn, rwTarg, rwRes, rwLevScr] at h)

lemma rootLevWires_lab_eq :
    (rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).lab = rwLabRC := by
  funext i
  refine Fin.addCases (m := Lr0 + Lc0) (n := 0) (fun i1 => ?_) (fun k => k.elim0) i
  refine Fin.addCases (m := Lr0) (n := Lc0) (fun ir => ?_) (fun ic => ?_) i1
  · rw [LevWires.lab, Fin.append_left, Fin.append_left]; rfl
  · rw [LevWires.lab, Fin.append_left, Fin.append_right]; rfl

lemma rootGridWires_rw (i : Fin nTr0) (d : Fin 3) :
    RootGridWires (rwEr (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
      rwEc rwBa rwBb rwAcc (rwRes i d) where
  hba := rwBa_injective
  hbb := rwBb_injective
  her_r := fun _ _ => by simp [rwEr, rwRes]
  hec_r := fun _ _ => by simp [rwEc, rwRes]
  her_ba := fun _ _ => by simp [rwEr, rwBa]
  her_bb := fun _ _ => by simp [rwEr, rwBb]
  hec_ba := fun _ _ => by simp [rwEc, rwBa]
  hec_bb := fun _ _ => by simp [rwEc, rwBb]
  hr_ba := fun _ _ => by simp [rwRes, rwBa]
  hr_bb := fun _ _ => by simp [rwRes, rwBb]
  hba_bb := fun _ _ => by simp [rwBa, rwBb]
  hba_acc := fun _ => by simp [rwBa, rwAcc]
  hbb_acc := fun _ => by simp [rwBb, rwAcc]
  hr_acc := fun _ => by simp [rwRes, rwAcc]

/-- Split description lookup table `P_root` passed to `(root hl).build Lr Lc 0`. -/
def rootP (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1))
    (r : Bits (Fin Lr0)) (c : Bits (Fin Lc0)) (_ : Bits (Fin 0)) :
    Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) :=
  xs ((Fin.append r c) ∘ (eRootLab L).symm)

lemma rootP_eval (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1))
    (z : Bits RW) (a : Bits (Fin 0)) :
    rootP xs (z ∘ rwLabR) (z ∘ rwLabC) a = xs (z ∘ rwLabRaw) := by
  unfold rootP
  congr 1
  funext k
  set j := (eRootLab L).symm k with hj
  have hkj : eRootLab L j = k := Equiv.apply_symm_apply _ k
  simp only [Function.comp_apply, ← hj]
  revert hkj
  refine Fin.addCases (m := Lr0) (n := Lc0) (fun ir hkj => ?_) (fun ic hkj => ?_) j
  · simp [rwLabR, rwLabRC, hkj, Fin.append_left]
  · simp [rwLabC, rwLabRC, hkj, Fin.append_right]

lemma loB_comp_rwLabRC (z : Bits RW) : loB (z ∘ rwLabRC) = z ∘ rwLabR := rfl
lemma hiB_comp_rwLabRC (z : Bits RW) : hiB (z ∘ rwLabRC) = z ∘ rwLabC := rfl

lemma labR_zero_eq_loB (u : Bits (Fin (Lr0 + Lc0 + 0))) :
    Prop21.labR (Lr := Lr0) (Lc := Lc0) (Lin := 0) u = loB (Lz := Lr0) (Lh := Lc0) u := by
  funext i; rfl

lemma labC_zero_eq_hiB (u : Bits (Fin (Lr0 + Lc0 + 0))) :
    Prop21.labC (Lr := Lr0) (Lc := Lc0) (Lin := 0) u = hiB (Lz := Lr0) (Lh := Lc0) u := by
  funext j; rfl

/-- Stage 1a: `modeConvG` + row one-hot decoder (stays active through the level call). -/
def rootPreBase : List (Gate RW) :=
  modeConvG rwMu rwAdj rwEn ++ Circ.decoder Lr0 rwLabR rwEr

/-- Stage 1b: column one-hot decoder (uncomputed before the level call). -/
def rootDecC : List (Gate RW) :=
  Circ.decoder Lc0 rwLabC rwEc

/-- Stage 2: sequential `3 * nTr0` `rootGridPrep` calls preparing all root pending phase states. -/
noncomputable def rootGridPrepAll
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) : List (Gate RW) :=
  (List.finRange nTr0 ×ˢ List.finRange 3).flatMap fun p =>
    rootGridPrep rwEr rwEc rwBa rwBb rwAcc (rwRes p.1 p.2)
      (fun r c => mat (rootP xs r c Fin.elim0) p.1)

/-! ### Part 3: Elementary property and exact semantics of `rootCirc` -/

lemma rootPreBase_classical :
    ∀ g ∈ (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)),
      Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact modeConvG_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

lemma rootDecC_classical :
    ∀ g ∈ (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)),
      Circ.Classical g :=
  Circ.decoder_classical _ _ _

lemma rootPreBase_elem :
    ∀ g ∈ (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)), g.Elem := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact modeConvG_elem (by simp [rwMu, rwAdj]) (by simp [rwMu, rwEn]) (by simp [rwMu, rwEn]) g hg
  · exact decoder_elem _ _ _ rwEr_injective (fun _ _ => by simp [rwLabR, rwLabRC, rwLabRaw, rwEr]) g hg

lemma rootDecC_elem :
    ∀ g ∈ (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)), g.Elem :=
  decoder_elem _ _ _ rwEc_injective (fun _ _ => by simp [rwLabC, rwLabRC, rwLabRaw, rwEc])

lemma rootGridPrepAll_elem
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    ∀ g ∈ (rootGridPrepAll (scrRoot := scrRoot) mat xs), g.Elem := by
  intro g hg
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  exact rootGridPrep_elem (rootGridWires_rw p.1 p.2) _ g hp

/-- Classical action of `rootPreBase` on any clean-temporary state `z`. -/
lemma listFn_rootPreBase (z : Bits RW) (hclean : ∀ t, z (.inr t) = false) :
    let z1 := Circ.listFn rootPreBase z
    (∀ p, z1 (.inl p) = z (.inl p)) ∧
    z1 rwAdj = z (rwMu 1) ∧
    z1 rwEn = xor (z (rwMu 0)) (z (rwMu 1)) ∧
    (∀ r, z1 (rwEr r) = decide (z ∘ rwLabR = r)) ∧
    (∀ c, z1 (rwEc c) = false) ∧
    (∀ p, z1 (rwBa p) = false) ∧
    (∀ q, z1 (rwBb q) = false) ∧
    z1 rwAcc = false ∧
    (∀ i d β, z1 (rwRes i d β) = false) ∧
    (∀ s, z1 (rwLevScr s) = false) := by
  have hm := listFn_modeConvG
    (μ := rwMu (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
    (adj := rwAdj) (en := rwEn)
    (by simp [rwMu, rwAdj]) (by simp [rwMu, rwAdj])
    (by simp [rwMu, rwEn]) (by simp [rwMu, rwEn]) (by simp [rwAdj, rwEn])
    z (hclean _) (hclean _)
  set z0 := Circ.listFn (modeConvG rwMu rwAdj rwEn) z with hz0
  have hz0_off : ∀ v, v ≠ rwAdj → v ≠ rwEn → z0 v = z v := fun v ha he => by
    rw [hm, Function.update_of_ne he, Function.update_of_ne ha]
  have hz0_er : ∀ r, z0 (rwEr r) = false := fun r => by
    rw [hz0_off _ (by simp [rwEr, rwAdj]) (by simp [rwEr, rwEn])]; exact hclean _
  have hz0_labR : z0 ∘ rwLabR = z ∘ rwLabR := funext fun i =>
    hz0_off (rwLabR i) (by simp [rwLabR, rwLabRC, rwLabRaw, rwAdj])
      (by simp [rwLabR, rwLabRC, rwLabRaw, rwEn])
  obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder Lr0 rwLabR rwEr rwEr_injective
    (fun _ _ => by simp [rwLabR, rwLabRC, rwLabRaw, rwEr]) z0 hz0_er
  have hz1 : Circ.listFn rootPreBase z = Circ.listFn (Circ.decoder Lr0 rwLabR rwEr) z0 := by
    simp [rootPreBase, Circ.listFn_append, hz0]
  dsimp only
  rw [hz1]
  refine ⟨fun p => ?_, ?_, ?_, fun r => ?_, fun c => ?_, fun p => ?_, fun q => ?_, ?_,
      fun i d β => ?_, fun s => ?_⟩
  · rw [hd2 _ (fun _ => by simp [rwEr]), hz0_off _ (by simp [rwAdj]) (by simp [rwEn])]
  · rw [hd2 _ (fun _ => by simp [rwEr, rwAdj]), hm,
      Function.update_of_ne (by simp [rwAdj, rwEn]), Function.update_self]
  · rw [hd2 _ (fun _ => by simp [rwEr, rwEn]), hm, Function.update_self]
  · rw [hd1 r, hz0_labR]
  · rw [hd2 _ (fun _ => by simp [rwEr, rwEc]),
      hz0_off _ (by simp [rwEc, rwAdj]) (by simp [rwEc, rwEn])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwEr, rwBa]),
      hz0_off _ (by simp [rwBa, rwAdj]) (by simp [rwBa, rwEn])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwEr, rwBb]),
      hz0_off _ (by simp [rwBb, rwAdj]) (by simp [rwBb, rwEn])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwEr, rwAcc]),
      hz0_off _ (by simp [rwAcc, rwAdj]) (by simp [rwAcc, rwEn])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwEr, rwRes]),
      hz0_off _ (by simp [rwRes, rwAdj]) (by simp [rwRes, rwEn])]; exact hclean _
  · rw [hd2 _ (fun _ => by simp [rwEr, rwLevScr]),
      hz0_off _ (by simp [rwLevScr, rwAdj]) (by simp [rwLevScr, rwEn])]; exact hclean _

/-- Support of `Circ.listOp rootPreBase * cleanEmb` satisfies `rootLevWires.Good`. -/
lemma supp_preBase_good :
    ∀ z k, (Circ.listOp (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) *
        cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrRoot)) z k ≠ 0 →
      (rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).Good z ∧
      (∀ c, z (rwEc c) = false) ∧ (∀ p, z (rwBa p) = false) ∧
      (∀ q, z (rwBb q) = false) ∧ z rwAcc = false := by
  intro z k hzk
  rw [Circ.listOp_classical _ rootPreBase_classical, cleanEmb, mul_bemb_apply, mono_apply] at hzk
  split_ifs at hzk with hz
  · subst hz
    have hclean : ∀ t, (Sum.elim k (fun _ => false) : Bits RW) (.inr t) = false := fun _ => rfl
    obtain ⟨hpers, _, _, her, hec, hba, hbb, hacc, hres, hscr⟩ :=
      listFn_rootPreBase (Sum.elim k fun _ => false) hclean
    have hlabR : Circ.listFn rootPreBase (Sum.elim k fun _ => false) ∘ rwLabR =
        (Sum.elim k fun _ => false) ∘ rwLabR := funext fun i => hpers _
    refine ⟨⟨fun r a => ?_, ⟨hres, hscr⟩⟩, hec, hba, hbb, hacc⟩
    have ha : Circ.listFn rootPreBase (Sum.elim k fun _ => false) ∘
        (rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).labIn = a :=
      funext fun x => x.elim0
    show Circ.listFn rootPreBase (Sum.elim k fun _ => false) (rwEr r) = _
    rw [her r]
    change decide ((Sum.elim k fun _ => false) ∘ rwLabR = r) =
      decide (Circ.listFn rootPreBase (Sum.elim k fun _ => false) ∘ rwLabR = r ∧
        Circ.listFn rootPreBase (Sum.elim k fun _ => false) ∘
          (rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).labIn = a)
    rw [hlabR, ha]
    simp
  · exact absurd rfl hzk

/-- Support of `Circ.listOp rootDecC * (Circ.listOp rootPreBase * cleanEmb)` satisfies
`GoodRootGrid`. -/
lemma supp_preSetup_goodRootGrid :
    ∀ z k, (Circ.listOp (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) *
        (Circ.listOp (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) *
          cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrRoot))) z k ≠ 0 →
      GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z := by
  intro z k hzk
  rw [Circ.listOp_classical _ rootDecC_classical, mono_mul_apply] at hzk
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzk
  split_ifs at hy with hzy
  · rw [rootDecC] at hzy
    have hy0 : (Circ.listOp (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) *
        cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrRoot)) y k ≠ 0 :=
      right_ne_zero_of_mul hy
    obtain ⟨⟨hG, -⟩, hec, hba, hbb, hacc⟩ := supp_preBase_good y k hy0
    obtain ⟨hd1, hd2⟩ := Circ.listFn_decoder Lc0 rwLabC rwEc rwEc_injective
      (fun _ _ => by simp [rwLabC, rwLabRC, rwLabRaw, rwEc]) y hec
    have hlabRC : z ∘ rwLabRC = y ∘ rwLabRC := funext fun i => by
      change z (rwLabRC i) = y (rwLabRC i)
      rw [hzy, hd2 _ (fun _ => by simp [rwLabRC, rwLabRaw, rwEc])]
    refine ⟨fun i => ?_, fun j => ?_, fun p => ?_, fun q => ?_, ?_⟩
    · rw [hzy, hd2 _ (fun _ => by simp [rwEr, rwEc]), ← hzy, hlabRC, loB_comp_rwLabRC]
      have hGi := hG i Fin.elim0
      have ha : y ∘ (rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).labIn =
          Fin.elim0 := funext fun x => x.elim0
      rw [ha] at hGi
      have hGi' : y (rwEr i) = decide (y ∘ rwLabR = i ∧ (Fin.elim0 : Bits (Fin 0)) = Fin.elim0) := hGi
      simpa using hGi'
    · rw [hzy, hd1 j, ← hzy, hlabRC, hiB_comp_rwLabRC]
    · rw [hzy, hd2 _ (fun _ => by simp [rwBa, rwEc]), hba p]
    · rw [hzy, hd2 _ (fun _ => by simp [rwBb, rwEc]), hbb q]
    · rw [hzy, hd2 _ (fun _ => by simp [rwAcc, rwEc]), hacc]
  · exact absurd rfl hy

/-- One `pendOne` step preserves `GoodRootGrid`. -/
private lemma supp_pendOne_goodRootGrid {K_in : Type*} {E : Matrix (Bits RW) K_in ℂ}
    (i : Fin nTr0) (d : Fin 3)
    (Q : Bits (Fin (Lr0 + Lc0)) → Matrix (Fin (w0 + w0)) (Fin (w0 + w0)) (ZMod 2))
    (hE : ∀ z k, E z k ≠ 0 → GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z) :
    ∀ z k, (pendOne (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
        (rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) i d) Q * E) z k ≠ 0 →
      GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z := by
  let labRC : Fin (Lr0 + Lc0) → RW :=
    rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)
  let resID : Fin (w0 + w0) → RW :=
    rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) i d
  have h1 : ∀ z k, (Circ.listOp (Circ.hReg resID) * E) z k ≠ 0 →
      GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z := by
    apply Parity.supp_listOp_mul (Parity.frame_hReg resID) _ hE
    intro z z' hagree
    have hlab : z ∘ rwLabRC = z' ∘ rwLabRC := funext fun a =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwLabRC, rwLabRaw, rwRes] at hβ)
    have her : ∀ r, z (rwEr r) = z' (rwEr r) := fun r =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwEr, rwRes] at hβ)
    have hec : ∀ c, z (rwEc c) = z' (rwEc c) := fun c =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwEc, rwRes] at hβ)
    have hba : ∀ p, z (rwBa p) = z' (rwBa p) := fun p =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwBa, rwRes] at hβ)
    have hbb : ∀ q, z (rwBb q) = z' (rwBb q) := fun q =>
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwBb, rwRes] at hβ)
    have hacc : z rwAcc = z' rwAcc :=
      hagree _ (by rintro ⟨β, hβ⟩; simp [resID, rwAcc, rwRes] at hβ)
    simp only [GoodRootGrid, hlab, her, hec, hba, hbb, hacc]
  intro z k hzk
  change (pendOne labRC resID Q * E) z k ≠ 0 at hzk
  rw [pendOne, Matrix.mul_assoc, selQ, mono_mul_apply] at hzk
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzk
  split_ifs at hy with hzy
  · rw [hzy]
    exact h1 y k (right_ne_zero_of_mul hy)
  · exact absurd rfl hy

/-- Induction over a list of pending slots for `rootGridPrep`. -/
private lemma listOp_rootGridPrep_flatMap
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    ∀ (slots : List (Fin nTr0 × Fin 3)) {K_in : Type*} {E : Matrix (Bits RW) K_in ℂ},
      (∀ z k, E z k ≠ 0 → GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z) →
      Circ.listOp (slots.flatMap fun p =>
        rootGridPrep rwEr rwEc rwBa rwBb rwAcc (rwRes p.1 p.2)
          (fun r c => mat (rootP xs r c Fin.elim0) p.1)) * E =
      (slots.reverse.map fun p =>
        pendOne rwLabRC (rwRes p.1 p.2)
          (fun x => Parity.blockQ (mat (rootP xs (loB x) (hiB x) Fin.elim0) p.1))).prod * E
  | [], _, E, _ => by simp [Circ.listOp]
  | p :: slots, _, E, hE => by
    rw [List.flatMap_cons, Circ.listOp_append, Matrix.mul_assoc]
    have hstep := listOp_rootGridPrep_mul (rootGridWires_rw p.1 p.2)
      (fun _ _ => by simp [rwLabRC, rwLabRaw, rwRes])
      (fun r c => mat (rootP xs r c Fin.elim0) p.1) hE
    rw [hstep, ← pendOne]
    have hE' := supp_pendOne_goodRootGrid p.1 p.2
      (fun x => Parity.blockQ (mat (rootP xs (loB x) (hiB x) Fin.elim0) p.1)) hE
    rw [listOp_rootGridPrep_flatMap mat xs slots hE']
    simp only [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.mul_assoc]

/-- Exact action of `rootGridPrepAll`: prepares `pendAll rwLabRC rwRes ...`. -/
lemma listOp_rootGridPrepAll_mul
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1))
    {K_in : Type*} {E : Matrix (Bits RW) K_in ℂ}
    (hE : ∀ z k, E z k ≠ 0 → GoodRootGrid rwLabRC rwEr rwEc rwBa rwBb rwAcc z) :
    Circ.listOp (rootGridPrepAll (scrRoot := scrRoot) mat xs) * E =
      pendAll (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
        (rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
        (fun x i _ => Parity.blockQ (mat (rootP xs (loB x) (hiB x) Fin.elim0) i)) * E := by
  unfold rootGridPrepAll
  rw [listOp_rootGridPrep_flatMap mat xs _ hE]
  have hperm := pendAll_eq_perm
    (lab := rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
    (res := rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
    (rwRes_injective (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
    (fun _ _ _ _ => by simp [rwLabRC, rwLabRaw, rwRes])
    (fun x i _ => Parity.blockQ (mat (rootP xs (loB x) (hiB x) Fin.elim0) i))
    (List.reverse_perm (List.finRange nTr0 ×ˢ List.finRange 3))
  rw [hperm]

/-- `rootDecC.reverse` commutes with `pendAll rwLabRC rwRes Q`. -/
lemma comm_rootDecC_rev_pendAll
    (Q : Bits (Fin (Lr0 + Lc0)) → Fin nTr0 → Fin 3 →
      Matrix (Fin (w0 + w0)) (Fin (w0 + w0)) (ZMod 2)) :
    Circ.listOp (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse *
        pendAll (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
          (rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) Q =
      pendAll (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
          (rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)) Q *
        Circ.listOp (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse := by
  let decC : List (Gate RW) :=
    rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)
  let labRC : Fin (Lr0 + Lc0) → RW :=
    rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)
  let resA : Fin nTr0 → Fin 3 → Fin (w0 + w0) → RW :=
    rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)
  have hcl : ∀ g ∈ decC.reverse, Circ.Classical g :=
    Circ.classical_reverse rootDecC_classical
  have hfr : Circ.Frame decC.reverse
      (fun v => (∃ j, rwLabC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) j = v) ∨
        ∃ c, rwEc (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) c = v) :=
    (Circ.decoder_frame Lc0 _ _).reverse
  have hnotTgt : ∀ g ∈ decC.reverse, ∀ w ∈ g.targets,
      ∃ c, rwEc (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) c = w :=
    fun g hg w hw => Circ.decoder_targets Lc0 _ _ g (List.mem_reverse.1 hg) w hw
  have hcomm_one : ∀ (p : Fin nTr0 × Fin 3),
      Commute (Circ.listOp decC.reverse) (pendOne labRC (resA p.1 p.2) (fun x => Q x p.1 p.2)) := by
    intro p
    unfold pendOne
    have hcH : Commute (Circ.listOp decC.reverse) (Circ.listOp (Circ.hReg (resA p.1 p.2))) :=
      Parity.listOp_comm_of_disjoint hfr (Parity.frame_hReg (resA p.1 p.2))
        (fun v hv ⟨β, hβ⟩ => by
          rcases hv with ⟨j, hj⟩ | ⟨c, hc⟩
          · have := hj.trans hβ.symm; simp [resA, rwLabC, rwLabRC, rwLabRaw, rwRes] at this
          · have := hc.trans hβ.symm; simp [resA, rwEc, rwRes] at this)
    have hcS : Commute (Circ.listOp decC.reverse)
        (selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2)) := by
      show Circ.listOp decC.reverse * selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2) =
        selQ labRC (resA p.1 p.2) (fun x => Q x p.1 p.2) * Circ.listOp decC.reverse
      rw [Circ.listOp_classical _ hcl, selQ, mono_mul_mono, mono_mul_mono]
      congr 1
      funext z
      simp only [one_mul, mul_one]
      have hl' : Circ.listFn decC.reverse z ∘ labRC = z ∘ labRC := funext fun a =>
        Circ.listFn_apply_of_not_target z (labRC a) fun g hg hw => by
          obtain ⟨c, hc⟩ := hnotTgt g hg _ hw
          simp [labRC, rwEc, rwLabRC, rwLabRaw] at hc
      have hr' : Circ.listFn decC.reverse z ∘ resA p.1 p.2 = z ∘ resA p.1 p.2 := funext fun β =>
        Circ.listFn_apply_of_not_target z (resA p.1 p.2 β) fun g hg hw => by
          obtain ⟨c, hc⟩ := hnotTgt g hg _ hw
          simp [resA, rwEc, rwRes] at hc
      rw [hl', hr']
    exact hcS.mul_right hcH
  change Commute (Circ.listOp decC.reverse) (pendAll labRC resA Q)
  unfold pendAll
  have haux : ∀ (l : List (Fin nTr0 × Fin 3)),
      Commute (Circ.listOp decC.reverse)
        ((l.map fun p => pendOne labRC (resA p.1 p.2) (fun x => Q x p.1 p.2)).prod) := by
    intro l
    induction l with
    | nil => exact Commute.one_right _
    | cons p l ih => exact (hcomm_one p).mul_right ih
  exact haux _

/-- Entrywise formula for `modeSelect` on `Fin 2 ⊕ (Fin L ⊕ R)`. -/
private lemma modeSelect_apply_root {L' : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Bits (Fin L') → Op R) (a b : Bits (Fin 2 ⊕ (Fin L' ⊕ R))) :
    modeSelect W a b =
      if a ∘ Sum.inl = b ∘ Sum.inl ∧ (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl then
        modeOp (W ((a ∘ Sum.inr) ∘ Sum.inl)) (a ∘ Sum.inl)
          ((a ∘ Sum.inr) ∘ Sum.inr) ((b ∘ Sum.inr) ∘ Sum.inr)
      else 0 := by
  simp only [modeSelect, selectOp, Matrix.of_apply]
  by_cases hm : a ∘ Sum.inl = b ∘ Sum.inl
  · rw [if_pos hm]
    by_cases hlab : (a ∘ Sum.inr) ∘ Sum.inl = (b ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos ⟨hm, hlab⟩]
      have hi : a ∘ Sum.inr = b ∘ Sum.inr ↔ (a ∘ Sum.inr) ∘ Sum.inr = (b ∘ Sum.inr) ∘ Sum.inr :=
        ⟨fun h => congrArg (· ∘ Sum.inr) h,
         fun h => funext fun x => by
           rcases x with i | r
           · exact congrFun hlab i
           · exact congrFun h r⟩
      simp only [modeOp]
      split_ifs <;> simp [hlab, hi, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
    · rw [if_neg (fun h => hlab h.2)]
      have hi : ¬ a ∘ Sum.inr = b ∘ Sum.inr := fun h => hlab (congrArg (· ∘ Sum.inl) h)
      simp only [modeOp]
      split_ifs <;> simp [hlab, hi, Ne.symm hlab, Matrix.conjTranspose_apply, Matrix.of_apply]
  · rw [if_neg hm, if_neg (fun h => hm h.1)]

/-- Final bridge: `Colour.blk rwTarg (modeOp (decU ...)) * cleanEmb = cleanEmb * modeSelect finUnit`. -/
lemma blk_rwTarg_cleanEmb_eq
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    Colour.blk (rwTarg (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
        (fun z => modeOp (Round.decU hl (Depth.kk lD + 1) (xs (z ∘ rwLabRaw))) (z ∘ rwMu)) *
      cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrRoot) =
    cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrRoot) *
      modeSelect (fun y => Round.finUnit CSF.fam (xs y)) := by
  ext z' x
  rw [cleanEmb, mul_bemb_apply, bemb_mul_apply, Colour.blk_apply]
  -- Evaluate the RHS sum over `b : Bits (RootPers D L)`.
  have hrhs : (∑ b : Bits (RootPers D L),
      if z' = Sum.elim b (fun _ => false) then
        modeSelect (fun y => Round.finUnit CSF.fam (xs y)) b x
      else 0) =
      if z' ∘ Sum.inr = (fun _ => false) then
        modeSelect (fun y => Round.finUnit CSF.fam (xs y)) (z' ∘ Sum.inl) x
      else 0 := by
    by_cases h0 : z' ∘ Sum.inr = (fun _ => false)
    · rw [if_pos h0, Finset.sum_eq_single (z' ∘ Sum.inl)]
      · have heq : z' = Sum.elim (z' ∘ Sum.inl) (fun _ => false) := by
          funext v; rcases v with p | t
          · rfl
          · exact congrFun h0 t
        rw [if_pos heq]
      · intro b _ hb
        rw [if_neg (fun heq => hb (by funext p; exact (congrFun heq (.inl p)).symm))]
      · simp
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun heq => h0 (by funext t; exact congrFun heq (.inr t)))]
  rw [hrhs, modeSelect_apply_root]
  have hag_iff : AgreeOff (rwTarg (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
      z' (Sum.elim x fun _ => false) ↔
      z' ∘ Sum.inr = (fun _ => false) ∧
      (z' ∘ Sum.inl) ∘ Sum.inl = x ∘ Sum.inl ∧
      ((z' ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl = (x ∘ Sum.inr) ∘ Sum.inl := by
    constructor
    · intro hag
      refine ⟨funext fun t => hag (.inr t) (by rintro ⟨v, hv⟩; cases hv),
        funext fun b => hag (.inl (.inl b)) (by rintro ⟨v, hv⟩; cases hv),
        funext fun i => hag (.inl (.inr (.inl i))) (by rintro ⟨v, hv⟩; cases hv)⟩
    · rintro ⟨h0, h1, h2⟩ v hv
      rcases v with (b | (i | u)) | t
      · exact congrFun h1 b
      · exact congrFun h2 i
      · exact absurd ⟨(Round.eIface D hl).symm u, by simp [rwTarg]⟩ hv
      · exact congrFun h0 t
  by_cases hag : AgreeOff (rwTarg (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
      z' (Sum.elim x fun _ => false)
  · obtain ⟨h0, h1, h2⟩ := hag_iff.1 hag
    rw [if_pos hag, if_pos h0, if_pos ⟨h1, h2⟩]
    have hlab : (Sum.elim x fun _ => false : Bits RW) ∘ rwLabRaw = (x ∘ Sum.inr) ∘ Sum.inl := rfl
    have hmu : (Sum.elim x fun _ => false : Bits RW) ∘ rwMu = x ∘ Sum.inl := rfl
    have hfin : Round.finUnit CSF.fam (xs (((z' ∘ Sum.inl) ∘ Sum.inr) ∘ Sum.inl)) =
        liftOp (Round.eIface D hl) (Round.decU hl (Depth.kk lD + 1) (xs ((x ∘ Sum.inr) ∘ Sum.inl))) := by
      rw [h2, Round.finUnit, dif_pos hl]
    rw [hlab, hmu, hfin, h1]
    have hmode_lift : ∀ (U : Op (PW lD (Depth.kk lD + 1))) (μ : Bits (Fin 2))
        (a b : Bits (D ⊕ Fin (Round.concWork lD))),
        modeOp (liftOp (Round.eIface D hl) U) μ a b =
          modeOp U μ (a ∘ Round.eIface D hl) (b ∘ Round.eIface D hl) := by
      intro U μ a b
      have hAg : AgreeOff (Round.eIface D hl) a b :=
        fun v hv => absurd ⟨(Round.eIface D hl).symm v, Equiv.apply_symm_apply _ v⟩ hv
      unfold modeOp
      split_ifs
      · rw [liftOp_apply (Round.eIface D hl).injective, if_pos hAg]
      · rw [← liftOp_conjTranspose (Round.eIface D hl).injective,
          liftOp_apply (Round.eIface D hl).injective, if_pos hAg]
      · rw [Matrix.one_apply, Matrix.one_apply]
        have heq : a = b ↔ a ∘ Round.eIface D hl = b ∘ Round.eIface D hl :=
          ⟨fun h => by rw [h], fun h => funext fun u => by
            have := congrFun h ((Round.eIface D hl).symm u)
            simpa using this⟩
        simp only [heq]
    rw [hmode_lift]
    rfl
  · rw [if_neg hag]
    split_ifs with h0 h12
    · exact absurd (hag_iff.2 ⟨h0, h12.1, h12.2⟩) hag
    · rfl
    · rfl

end RootCircuit

section RootCircMain

variable {CSF : CoherentSeedFam} {SB : ScheduleBanks}
variable {D : Type} [Fintype D] [DecidableEq D]
variable {hl : 4095 ≤ Fintype.card D} {L : ℕ}

local notation "lD" => Fintype.card D
local notation "Lr0" => (L + 1) / 2
local notation "Lc0" => L / 2
local notation "w0" => wLevH SB.bank hl (Depth.kk lD + 1)
local notation "nTr0" => nTrH hl (Depth.kk lD + 1)

/-- Full structured root selection circuit on `RootWire ... (rootLv.scrN Lr0 Lc0 0)`. -/
noncomputable def rootCirc
    (rootLv : ElemLevel CSF SB hl (Depth.kk lD + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    Circ (RootWire SB D hl L Lr0 Lc0 (rootLv.scrN Lr0 Lc0 0)) :=
  (Circ.ofList (rootPreBase ++ rootDecC ++ rootGridPrepAll rootLv.mat xs ++ rootDecC.reverse)).seq <|
    (rootLv.build Lr0 Lc0 0 (rootP xs) rootLevWires).seq <|
      Circ.ofList rootPreBase.reverse

theorem rootCirc_elem
    (rootLv : ElemLevel CSF SB hl (Depth.kk lD + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    (rootCirc rootLv xs).Elem := by
  unfold rootCirc
  refine (Circ.elem_ofList ?_).seq
    ((rootLv.build_elem Lr0 Lc0 0 (rootP xs) rootLevWires).seq
      (Circ.elem_ofList (root_elem_reverse rootPreBase_elem)))
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact rootPreBase_elem g hg
  · exact rootDecC_elem g hg
  · exact rootGridPrepAll_elem rootLv.mat xs g hg
  · exact root_elem_reverse rootDecC_elem g hg

/-- **Exact `Implements` theorem for `rootCirc`.** -/
theorem rootCirc_implements
    (rootLv : ElemLevel CSF SB hl (Depth.kk lD + 1) (by omega) le_rfl)
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    Implements (rootCirc rootLv xs)
      (cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 (rootLv.scrN Lr0 Lc0 0)))
      (modeSelect fun y => Round.finUnit CSF.fam (xs y)) := by
  let scrR := rootLv.scrN Lr0 Lc0 0
  let preB : List (Gate (RootWire SB D hl L Lr0 Lc0 scrR)) :=
    rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)
  let decC : List (Gate (RootWire SB D hl L Lr0 Lc0 scrR)) :=
    rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)
  let gridP : List (Gate (RootWire SB D hl L Lr0 Lc0 scrR)) :=
    rootGridPrepAll (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR) rootLv.mat xs
  let E0 := cleanEmb (RootPers D L) (RootTmp SB hl Lr0 Lc0 scrR)
  let E_mid := Circ.listOp preB * E0
  let W_root := rootLevWires (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)
  -- Stage 1+2+3: prefix builds `pendAll W_root.lab W_root.res ... * E_mid`.
  have hpre :
      Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0 =
        pendAll W_root.lab W_root.res
          (fun u i _ => Parity.blockQ (rootLv.mat (rootP xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
          E_mid := by
    let P0 : Op (RootWire SB D hl L Lr0 Lc0 scrR) :=
      pendAll (rwLabRC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR))
        (rwRes (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR))
        (fun x i _ => Parity.blockQ (rootLv.mat (rootP xs (loB x) (hiB x) Fin.elim0) i))
    have h1 :
        Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0 =
          Circ.listOp decC.reverse *
            (Circ.listOp gridP * (Circ.listOp decC * E_mid)) := by
      simp only [Circ.listOp_append, E_mid, Matrix.mul_assoc]
    have h2 : Circ.listOp gridP * (Circ.listOp decC * E_mid) = P0 * (Circ.listOp decC * E_mid) :=
      listOp_rootGridPrepAll_mul (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)
        rootLv.mat xs supp_preSetup_goodRootGrid
    have h3 : Circ.listOp decC.reverse * P0 = P0 * Circ.listOp decC.reverse :=
      comm_rootDecC_rev_pendAll (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)
        (fun x i _ => Parity.blockQ (rootLv.mat (rootP xs (loB x) (hiB x) Fin.elim0) i))
    have h4 : Circ.listOp decC.reverse * Circ.listOp decC = 1 :=
      listOp_reverse_mul_classical rootDecC_classical
    have hP0_eq : P0 =
        pendAll W_root.lab W_root.res
          (fun u i _ => Parity.blockQ (rootLv.mat (rootP xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) := by
      dsimp only [P0]
      rw [rootLevWires_lab_eq]
      congr 1
    calc Circ.listOp (preB ++ decC ++ gridP ++ decC.reverse) * E0
        = Circ.listOp decC.reverse * (Circ.listOp gridP * (Circ.listOp decC * E_mid)) := h1
      _ = Circ.listOp decC.reverse * (P0 * (Circ.listOp decC * E_mid)) := by rw [h2]
      _ = (Circ.listOp decC.reverse * P0) * (Circ.listOp decC * E_mid) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (P0 * Circ.listOp decC.reverse) * (Circ.listOp decC * E_mid) := by rw [h3]
      _ = P0 * ((Circ.listOp decC.reverse * Circ.listOp decC) * E_mid) := by
            simp only [Matrix.mul_assoc]
      _ = P0 * E_mid := by rw [h4, Matrix.one_mul]
      _ = pendAll W_root.lab W_root.res
            (fun u i _ => Parity.blockQ (rootLv.mat (rootP xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
            E_mid := by rw [hP0_eq]
  have hrec_pre : RecordsAre
      (Circ.ofList (preB ++ decC ++ gridP ++ decC.reverse))
      E0
      (pendAll W_root.lab W_root.res
        (fun u i _ => Parity.blockQ (rootLv.mat (rootP xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
        E_mid) 1 [1] :=
    recordsAre_ofList_one hpre
  -- Stage 4: top-level `ElemLevel` call.
  have hrec_mid : RecordsAre (rootLv.build Lr0 Lc0 0 (rootP xs) W_root)
      (pendAll W_root.lab W_root.res
        (fun u i _ => Parity.blockQ (rootLv.mat (rootP xs (Prop21.labR u) (Prop21.labC u) (Prop21.labIn u)) i)) *
        E_mid)
      (Colour.blk W_root.targ (fun z =>
        execOp
          (Round.decU hl (Depth.kk lD + 1)
            (rootP xs (z ∘ W_root.labR) (z ∘ W_root.labC) (z ∘ W_root.labIn)))
          (z W_root.adj) (z W_root.en)) * E_mid)
      1 (teleWeights (tauRec SB hl (Depth.kk lD + 1))) :=
    rootLv.build_records Lr0 Lc0 0 (rootP xs) W_root E_mid fun z k hzk =>
      (supp_preBase_good z k hzk).1
  -- Stage 5: post-uncomputation `preB.reverse`.
  let B1 : Op (RootWire SB D hl L Lr0 Lc0 scrR) :=
    Colour.blk W_root.targ fun z =>
      execOp
        (Round.decU hl (Depth.kk lD + 1)
          (rootP xs (z ∘ W_root.labR) (z ∘ W_root.labC) (z ∘ W_root.labIn)))
        (z W_root.adj) (z W_root.en)
  let B2 : Op (RootWire SB D hl L Lr0 Lc0 scrR) :=
    Colour.blk W_root.targ fun z =>
      execOp
        (Round.decU hl (Depth.kk lD + 1)
          (rootP xs (Circ.listFn preB z ∘ W_root.labR)
            (Circ.listFn preB z ∘ W_root.labC)
            (Circ.listFn preB z ∘ W_root.labIn)))
        (Circ.listFn preB z W_root.adj) (Circ.listFn preB z W_root.en)
  have hpost :
      Circ.listOp preB.reverse * (B1 * E_mid) =
      E0 * modeSelect (fun y => Round.finUnit CSF.fam (xs y)) := by
    have hfr_pre : Circ.Frame preB (fun w => ¬∃ v, W_root.targ v = w) := by
      have h1 : Circ.Frame (modeConvG (rwMu (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR))
          rwAdj rwEn) (fun w => ¬∃ v, W_root.targ v = w) :=
        (modeConvG_frame _ _ _).mono fun w hw ⟨v, hv⟩ => by
          rcases hw with rfl | rfl | rfl | rfl <;>
            simp [W_root, LevWires.targ, rootLevWires, rwTarg, rwMu, rwAdj, rwEn] at hv
      have h2 : Circ.Frame (Circ.decoder Lr0
          (rwLabR (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrR)) rwEr)
          (fun w => ¬∃ v, W_root.targ v = w) :=
        (Circ.decoder_frame Lr0 _ _).mono fun w hw ⟨v, hv⟩ => by
          rcases hw with ⟨i, rfl⟩ | ⟨r, rfl⟩ <;>
            simp [W_root, LevWires.targ, rootLevWires, rwTarg, rwLabR, rwLabRC, rwLabRaw, rwEr] at hv
      exact h1.append h2
    have hoff : Colour.OffQ W_root.targ (Circ.listFn preB) :=
      Colour.offQ_listFn preB hfr_pre
    have hcomm : B1 * Circ.listOp preB = Circ.listOp preB * B2 := by
      rw [Circ.listOp_classical _ rootPreBase_classical]
      exact Colour.blk_mul_mono W_root.targ_injective hoff (Colour.readsOff_const 1) _
    have hstep1 : Circ.listOp preB.reverse * (B1 * E_mid) = B2 * E0 := by
      calc Circ.listOp preB.reverse * (B1 * (Circ.listOp preB * E0))
          = Circ.listOp preB.reverse * ((B1 * Circ.listOp preB) * E0) := by
              simp only [Matrix.mul_assoc]
        _ = (Circ.listOp preB.reverse * Circ.listOp preB) * (B2 * E0) := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = B2 * E0 := by rw [listOp_reverse_mul_classical rootPreBase_classical, Matrix.one_mul]
    rw [hstep1]
    have hcongr : B2 * E0 =
        Colour.blk W_root.targ (fun z =>
          modeOp (Round.decU hl (Depth.kk lD + 1) (xs (z ∘ rwLabRaw))) (z ∘ rwMu)) * E0 := by
      ext z' k
      dsimp only [B2, E0]
      rw [cleanEmb, mul_bemb_apply, mul_bemb_apply, Colour.blk_apply, Colour.blk_apply]
      split_ifs with hag
      · set z0 : Bits (RootWire SB D hl L Lr0 Lc0 scrR) := Sum.elim k fun _ => false
        have hclean : ∀ t, z0 (.inr t) = false := fun _ => rfl
        obtain ⟨hpers, hadj, hen, -⟩ := listFn_rootPreBase z0 hclean
        have hR : Circ.listFn preB z0 ∘ W_root.labR = z0 ∘ rwLabR :=
          funext fun i => hpers _
        have hC : Circ.listFn preB z0 ∘ W_root.labC = z0 ∘ rwLabC :=
          funext fun j => hpers _
        have hA : Circ.listFn preB z0 W_root.adj = z0 (rwMu 1) := hadj
        have hE : Circ.listFn preB z0 W_root.en = xor (z0 (rwMu 0)) (z0 (rwMu 1)) := hen
        have hOp :
            execOp
              (Round.decU hl (Depth.kk lD + 1)
                (rootP xs (Circ.listFn preB z0 ∘ W_root.labR)
                  (Circ.listFn preB z0 ∘ W_root.labC)
                  (Circ.listFn preB z0 ∘ W_root.labIn)))
              (Circ.listFn preB z0 W_root.adj) (Circ.listFn preB z0 W_root.en) =
            modeOp (Round.decU hl (Depth.kk lD + 1) (xs (z0 ∘ rwLabRaw))) (z0 ∘ rwMu) := by
          rw [hR, hC, hA, hE, rootP_eval xs z0]
          exact execOp_modeConv _ (z0 ∘ rwMu)
        exact congrFun (congrFun hOp _) _
      · rfl
    rw [hcongr]
    exact blk_rwTarg_cleanEmb_eq xs
  have hrec_post : RecordsAre (Circ.ofList preB.reverse) (B1 * E_mid)
      (E0 * modeSelect (fun y => Round.finUnit CSF.fam (xs y))) 1 [1] :=
    recordsAre_ofList_one hpost
  have hrec_all : RecordsAre (rootCirc rootLv xs) E0
      (E0 * modeSelect (fun y => Round.finUnit CSF.fam (xs y))) 1
      (teleWeights (tauRec SB hl (Depth.kk lD + 1))) :=
    recordsAre_seq_one_left hrec_pre (recordsAre_seq_one_right hrec_mid hrec_post)
  exact implements_of_recordsAre hrec_all (validWeights_teleWeights _)

/-! ### Part 4: Resource counts of `rootCirc` and `rootSelectOfLevel` -/

lemma tof_rootGridPrepAll_le {scrRoot : ℕ}
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    ((rootGridPrepAll (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) mat xs).map Gate.tof).sum ≤
      3 * nTr0 * (2 * (2 ^ Lr0 + 2 ^ Lc0) * w0) := by
  unfold rootGridPrepAll
  rw [Circ.sum_map_flatMap]
  have hbound : ∀ p ∈ List.finRange nTr0 ×ˢ List.finRange 3,
      ((rootGridPrep (rwEr (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
          rwEc rwBa rwBb rwAcc (rwRes p.1 p.2)
        (fun r c => mat (rootP xs r c Fin.elim0) p.1)).map Gate.tof).sum ≤
      2 * (2 ^ Lr0 + 2 ^ Lc0) * w0 := fun p _ => tof_rootGridPrep_le _ _ _ _ _ _ _
  have hsum : ∀ (l : List (Fin nTr0 × Fin 3)) (f : Fin nTr0 × Fin 3 → ℕ) (B : ℕ),
      (∀ a ∈ l, f a ≤ B) → (l.map f).sum ≤ l.length * B := by
    intro l f B h
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      omega
  have hlen : (List.finRange nTr0 ×ˢ List.finRange 3).length = 3 * nTr0 := by
    have hcard : ∀ (l₁ : List (Fin nTr0)) (l₂ : List (Fin 3)),
        (l₁ ×ˢ l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [SProd.sprod, List.product]
      | cons a l ih =>
        change (l₂.map (Prod.mk a) ++ (l ×ˢ l₂)).length = (l.length + 1) * l₂.length
        rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]
    rw [hcard, List.length_finRange, List.length_finRange, mul_comm]
  exact (hsum _ _ _ hbound).trans (by rw [hlen])

lemma length_rootGridPrepAll_le {scrRoot : ℕ}
    (mat : Round.FDesc (CSF.fam lD) (Depth.kk lD + 1) → Fin nTr0 →
      Matrix (Fin w0) (Fin w0) (ZMod 2))
    (xs : Bits (Fin L) → Round.FDesc (CSF.fam lD) (Depth.kk lD + 1)) :
    ((rootGridPrepAll (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot) mat xs).length : ℝ) ≤
      (3 * (nTr0 : ℝ)) *
        (2 * ((w0 + w0 : ℕ) : ℝ) +
         2 * ((2 : ℝ) ^ Lr0 + (2 : ℝ) ^ Lc0) * (w0 : ℝ) +
         2 * (2 : ℝ) ^ Lc0 * (w0 : ℝ) +
         24 * ((((2 : ℝ) ^ Lr0 * (w0 : ℝ)) * ((2 : ℝ) ^ Lc0 * (w0 : ℝ))) /
           Real.logb 2 (2 + (2 : ℝ) ^ Lc0 * (w0 : ℝ)) + (2 : ℝ) ^ Lc0 * (w0 : ℝ))) := by
  unfold rootGridPrepAll
  rw [List.length_flatMap]
  have hsum : ∀ (l : List (Fin nTr0 × Fin 3)) (f : Fin nTr0 × Fin 3 → ℕ) (B : ℝ),
      (∀ a ∈ l, (f a : ℝ) ≤ B) → ((l.map f).sum : ℝ) ≤ (l.length : ℝ) * B := by
    intro l f B h
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      linarith
  have hlen : ((List.finRange nTr0 ×ˢ List.finRange 3).length : ℝ) = 3 * (nTr0 : ℝ) := by
    have hcard : ∀ (l₁ : List (Fin nTr0)) (l₂ : List (Fin 3)),
        (l₁ ×ˢ l₂).length = l₁.length * l₂.length := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp [SProd.sprod, List.product]
      | cons a l ih =>
        change (l₂.map (Prod.mk a) ++ (l ×ˢ l₂)).length = (l.length + 1) * l₂.length
        rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]
    rw [hcard, List.length_finRange, List.length_finRange]
    push_cast; ring
  have hres := hsum (List.finRange nTr0 ×ˢ List.finRange 3)
    (fun p => (rootGridPrep (rwEr (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot))
        rwEc rwBa rwBb rwAcc (rwRes p.1 p.2)
      (fun r c => mat (rootP xs r c Fin.elim0) p.1)).length) _
    (fun p _ => length_rootGridPrep_le _ _ _ _ _ _ _)
  rwa [hlen] at hres

end RootCircMain

/-! ### Part 5: Master root selection theorem `rootSelectOfLevel` -/

private lemma linExpr_dom {a b c d' e f g h i K x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5)
    (hx6 : 0 ≤ x6) (hx7 : 0 ≤ x7) (hx8 : 0 ≤ x8) (hx9 : 0 ≤ x9)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) (hd : d' ≤ K) (he : e ≤ K)
    (hf : f ≤ K) (hg : g ≤ K) (hh : h ≤ K) (hi : i ≤ K) :
    a * x1 + b * x2 + c * x3 + d' * x4 + e * x5 + f * x6 + g * x7 + h * x8 + i * x9 ≤
      K * (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) := by
  have t1 := mul_le_mul_of_nonneg_right ha hx1
  have t2 := mul_le_mul_of_nonneg_right hb hx2
  have t3 := mul_le_mul_of_nonneg_right hc hx3
  have t4 := mul_le_mul_of_nonneg_right hd hx4
  have t5 := mul_le_mul_of_nonneg_right he hx5
  have t6 := mul_le_mul_of_nonneg_right hf hx6
  have t7 := mul_le_mul_of_nonneg_right hg hx7
  have t8 := mul_le_mul_of_nonneg_right hh hx8
  have t9 := mul_le_mul_of_nonneg_right hi hx9
  linarith

/-- **Root coherent selection from any top-level `ElemLevel` family**:
given ANY `CSF : CoherentSeedFam`, `SB : ScheduleBanks`, `hS : AbsSupply`, and ANY family
`root hl : ElemLevel CSF SB hl (Depth.kk l + 1)` with uniform six-counter cost bounds across all
`l ≥ 4095`, constructs an explicit universal constant `Csel` satisfying
`Round.SelectWith (Round.finCore CSF.fam hS) Csel`. -/
theorem rootSelectOfLevel (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    (hS : ∀ l (hl : 4095 ≤ l), Round.AbsSupply (CSF.fam l) hl)
    (root : ∀ {l : ℕ} (hl : 4095 ≤ l),
      ElemLevel CSF SB hl (Depth.kk l + 1) (by omega) le_rfl)
    {C_lin C_ind C_prod : ℝ} (hClin : 0 ≤ C_lin) (_hCind : 0 ≤ C_ind) (hCprod : 0 ≤ C_prod)
    (hT : ∀ {l : ℕ} (hl : 4095 ≤ l), ((root hl).cost.T_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ l)
    (hG : ∀ {l : ℕ} (hl : 4095 ≤ l), ((root hl).cost.G_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ l)
    (hW : ∀ {l : ℕ} (hl : 4095 ≤ l), ((root hl).cost.W_loc : ℝ) ≤ C_lin * (2 : ℝ) ^ l)
    (hRT : ∀ {l : ℕ} (hl : 4095 ≤ l), ((root hl).cost.readTot : ℝ) ≤ C_lin * (2 : ℝ) ^ l)
    (hI : ∀ {l : ℕ} (hl : 4095 ≤ l),
      ((root hl).cost.indOps : ℝ) ≤ C_ind * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l))
    (hRP : ∀ {l : ℕ} (hl : 4095 ≤ l),
      ((root hl).cost.readProd : ℝ) ≤
        C_prod * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) * (2 : ℝ) ^ l) :
    ∃ Csel : ℝ, Round.SelectWith (Round.finCore CSF.fam hS) Csel := by
  set C0 : ℝ := Real.sqrt SB.C_A with hC0_def
  set C1 : ℝ := max C_ind 1 with hC1_def
  set C2 : ℝ := max C_lin C_prod with hC2_def
  set S0 : ℝ := (2 : ℝ) ^ 78 with hS0_def
  set Kt : ℝ := 10 + 6 * S0 + C_lin with hKt_def
  set Kw : ℝ := 210 + 6 * S0 + C_lin with hKw_def
  set Ko1 : ℝ := Kw + 130 + 84 * S0 + C_lin with hKo1_def
  set Ko2 : ℝ := 72 * S0 with hKo2_def
  set Ko3 : ℝ := 96 with hKo3_def
  have hC0 : 1 ≤ C0 := Real.one_le_sqrt.2 SB.one_le_C_A
  have hC1 : 0 ≤ C1 := le_trans zero_le_one (le_max_right _ _)
  have hC2 : 0 ≤ C2 := le_trans hClin (le_max_left _ _)
  have hS0 : 0 ≤ S0 := by positivity
  have hKt : 0 ≤ Kt := by linarith
  have hKw : 0 ≤ Kw := by linarith
  have hKo1 : 0 ≤ Ko1 := by linarith
  have hKo2 : 0 ≤ Ko2 := by linarith
  have hKo3 : 0 ≤ Ko3 := by norm_num
  refine ⟨cselConst C0 C1 C2 Kt Kw Ko1 Ko2 Ko3, fun D _ _ hl L xs => ?_⟩
  let l := Fintype.card D
  let Lr := (L + 1) / 2
  let Lc := L / 2
  let rootLv := root hl
  let scrRoot := rootLv.scrN Lr Lc 0
  let Tmp := RootTmp SB hl Lr Lc scrRoot
  set t := Fintype.card Tmp with ht_def
  let eT : Tmp ≃ Fin t := Fintype.equivFin Tmp
  let cRaw := rootCirc (SB := SB) (D := D) (hl := hl) (L := L) rootLv xs
  let cs := cRaw.map (Sum.map id eT)
  have hfinj : Function.Injective (Sum.map (id : RootPers D L → RootPers D L) eT) :=
    Sum.map_injective.2 ⟨Function.injective_id, eT.injective⟩
  have helem : cs.Elem := (rootCirc_elem rootLv xs).map hfinj
  have himp : Implements cs
      (cleanEmb (RootPers D L) (Fin t))
      (modeSelect fun y => Round.finUnit CSF.fam (xs y)) :=
    implements_map_rootTemps eT (rootCirc_implements rootLv xs)
  -- Unpack `LevelBounds` at `Lin = 0`.
  obtain ⟨hbW, hbT, hbG⟩ := rootLv.build_bounds Lr Lc 0 (rootP xs) rootLevWires
  simp only [pow_zero, mul_one] at hbW hbT hbG
  set w0R : ℝ := (wLevH SB.bank hl (Depth.kk l + 1) : ℝ) with hw0R_def
  set nTr0R : ℝ := (nTrH hl (Depth.kk l + 1) : ℝ) with hnTr0R_def
  set A_max : ℝ := C1 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) with hA_def
  set R_tot : ℝ := C2 * (2 : ℝ) ^ l with hR_def
  set d : ℝ := (2 : ℝ) ^ l with hd_def
  set Mr : ℝ := (2 : ℝ) ^ Lr with hMr_def
  set Mc : ℝ := (2 : ℝ) ^ Lc with hMc_def
  set linExpr : ℝ := Mr * (d + w0R + A_max) + Mc * (d + w0R + R_tot) + d + (l : ℝ) + (L : ℝ)
  have hlinEq : linExpr =
      Mr * d + Mr * w0R + Mr * A_max + Mc * d + Mc * w0R + Mc * R_tot + d + (l : ℝ) + (L : ℝ) := by
    dsimp only [linExpr]; ring
  have hd1 : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hMr1 : 1 ≤ Mr := one_le_pow₀ (by norm_num)
  have hMc1 : 1 ≤ Mc := one_le_pow₀ (by norm_num)
  have hw0_nn : 0 ≤ w0R := Nat.cast_nonneg _
  have hw0_le : w0R ≤ C0 * d := wLevH_root_le SB hl
  have hnTr_le : nTr0R ≤ S0 := by dsimp only [nTr0R, S0]; exact_mod_cast nTrH_root_le hl
  have hA0 : 0 ≤ A_max := by positivity
  have hR0 : 0 ≤ R_tot := by positivity
  have hI_le : (rootLv.cost.indOps : ℝ) ≤ A_max :=
    (hI hl).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  have hRT_le : (rootLv.cost.readTot : ℝ) ≤ R_tot :=
    (hRT hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hRP_le : (rootLv.cost.readProd : ℝ) ≤ A_max * R_tot := by
    have h1 : C_prod ≤ C1 * C2 := by
      have h1a : (1 : ℝ) ≤ C1 := le_max_right _ _
      have h1b : C_prod ≤ C2 := le_max_right _ _
      calc C_prod = 1 * C_prod := (one_mul _).symm
        _ ≤ C1 * C2 := mul_le_mul h1a h1b hCprod hC1
    calc (rootLv.cost.readProd : ℝ)
        ≤ C_prod * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) * d) := by
          have := hRP hl; linarith
      _ ≤ (C1 * C2) * (((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) * d) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = A_max * R_tot := by rw [hA_def, hR_def]; ring
  have hTloc_le : (rootLv.cost.T_loc : ℝ) ≤ C_lin * d := hT hl
  have hGloc_le : (rootLv.cost.G_loc : ℝ) ≤ C_lin * d := hG hl
  have hWloc_le : (rootLv.cost.W_loc : ℝ) ≤ C_lin * d := hW hl
  have hMr_le_Mrd : Mr ≤ Mr * d := le_mul_of_one_le_right (by positivity) hd1
  have hMc_le_Mcd : Mc ≤ Mc * d := le_mul_of_one_le_right (by positivity) hd1
  have hw0_le_Mrw : w0R ≤ Mr * w0R := le_mul_of_one_le_left hw0_nn hMr1
  have hI_Mr : (rootLv.cost.indOps : ℝ) * Mr ≤ Mr * A_max := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hI_le (by positivity)
  have hRT_Mc : (rootLv.cost.readTot : ℝ) * Mc ≤ Mc * R_tot := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hRT_le (by positivity)
  have hx1 : 0 ≤ Mr * d := by positivity
  have hx2 : 0 ≤ Mr * w0R := by positivity
  have hx3 : 0 ≤ Mr * A_max := by positivity
  have hx4 : 0 ≤ Mc * d := by positivity
  have hx5 : 0 ≤ Mc * w0R := by positivity
  have hx6 : 0 ≤ Mc * R_tot := by positivity
  have hx7 : 0 ≤ d := by positivity
  have hx8 : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
  have hx9 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  -- 1. Toffoli count bound
  have htof_le : (cs.tofCount : ℝ) ≤ Kt * linExpr := by
    have hmap : cs.tofCount = cRaw.tofCount := Circ.tofCount_map _ _
    have hraw : cRaw.tofCount =
        ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum +
        ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum +
        ((rootGridPrepAll (scrRoot := scrRoot) rootLv.mat xs).map Gate.tof).sum +
        ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum +
        (rootLv.build Lr Lc 0 (rootP xs) rootLevWires).tofCount +
        ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum := by
      simp only [cRaw, rootCirc, Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append,
        List.sum_append]
      ring
    have hpreT : ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum ≤
        2 ^ Lr := by
      simpa only [rootPreBase, List.map_append, List.sum_append, tof_modeConvG, tof_decoder,
        zero_add] using Nat.sub_le (2 ^ Lr) 1
    have hdecCT : ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum ≤
        2 ^ Lc := by
      simpa only [rootDecC, tof_decoder] using Nat.sub_le (2 ^ Lc) 1
    have hgridT := tof_rootGridPrepAll_le (scrRoot := scrRoot) rootLv.mat xs
    have hrev1 : ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum =
        ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum := by
      rw [List.map_reverse, List.sum_reverse]
    have hrev2 : ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.map Gate.tof).sum =
        ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).map Gate.tof).sum := by
      rw [List.map_reverse, List.sum_reverse]
    have hnat : cs.tofCount ≤
        2 * 2 ^ Lr + 2 * 2 ^ Lc +
        3 * nTrH hl (Depth.kk l + 1) * (2 * (2 ^ Lr + 2 ^ Lc) * wLevH SB.bank hl (Depth.kk l + 1)) +
        (rootLv.cost.T_loc + 8 * rootLv.cost.indOps * 2 ^ Lr + 4 * rootLv.cost.readTot * 2 ^ Lc) := by
      rw [hmap, hraw, hrev1, hrev2]
      dsimp only [l, Lr, Lc] at hpreT hdecCT hbT ⊢
      omega
    have hreal : (cs.tofCount : ℝ) ≤
        2 * Mr + 2 * Mc + 6 * nTr0R * (Mr + Mc) * w0R +
        ((rootLv.cost.T_loc : ℝ) + 8 * (rootLv.cost.indOps : ℝ) * Mr +
          4 * (rootLv.cost.readTot : ℝ) * Mc) := by
      have hcast : (cs.tofCount : ℝ) ≤
          ((2 * 2 ^ Lr + 2 * 2 ^ Lc +
            3 * nTrH hl (Depth.kk l + 1) * (2 * (2 ^ Lr + 2 ^ Lc) * wLevH SB.bank hl (Depth.kk l + 1)) +
            (rootLv.cost.T_loc + 8 * rootLv.cost.indOps * 2 ^ Lr +
              4 * rootLv.cost.readTot * 2 ^ Lc) : ℕ) : ℝ) := Nat.cast_le.2 hnat
      push_cast at hcast
      linarith only [hcast]
    have h3 : 6 * nTr0R * (Mr + Mc) * w0R ≤ 6 * S0 * (Mr * w0R + Mc * w0R) := by
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnTr_le (by norm_num : (0 : ℝ) ≤ 6))
        (by positivity : 0 ≤ (Mr + Mc) * w0R)
      linarith only [hstep]
    have h6 := linExpr_dom (K := Kt) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
      (a := 2) (b := 6 * S0) (c := 8) (d' := 2) (e := 6 * S0) (f := 4) (g := C_lin) (h := 0) (i := 0)
      (by linarith only [hKt_def, hS0, hClin]) (by linarith only [hKt_def, hClin])
      (by linarith only [hKt_def, hS0, hClin]) (by linarith only [hKt_def, hS0, hClin])
      (by linarith only [hKt_def, hClin]) (by linarith only [hKt_def, hS0, hClin])
      (by linarith only [hKt_def, hS0]) (by linarith only [hKt]) (by linarith only [hKt])
    rw [hlinEq]
    linarith only [hreal, hMr_le_Mrd, hMc_le_Mcd, h3, hI_Mr, hRT_Mc, hTloc_le, h6]
  -- 2. Width bound
  have hwid_le : (Fintype.card (RootPers D L ⊕ Fin t) : ℝ) ≤ Kw * linExpr := by
    have hcardT : t = 3 + 2 ^ Lr + 2 ^ Lc + 2 ^ Lr * wLevH SB.bank hl (Depth.kk l + 1) +
        2 ^ Lc * wLevH SB.bank hl (Depth.kk l + 1) +
        nTrH hl (Depth.kk l + 1) * 3 *
          (wLevH SB.bank hl (Depth.kk l + 1) + wLevH SB.bank hl (Depth.kk l + 1)) + scrRoot := by
      simp only [ht_def, Tmp, RootTmp, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      ring
    have hcardAll : Fintype.card (RootPers D L ⊕ Fin t) = 2 + L + l + Round.concWork l + t := by
      simp only [RootPers, Fintype.card_sum, Fintype.card_fin]
      dsimp only [l]
      ring
    have hconc : (Round.concWork l : ℝ) ≤ 200 * d := Round.concWork_le l
    have hscrR : (scrRoot : ℝ) ≤ (rootLv.cost.W_loc : ℝ) +
        4 * (rootLv.cost.indOps : ℝ) * Mr + 4 * (rootLv.cost.readTot : ℝ) * Mc := by
      have hcast : (scrRoot : ℝ) ≤ ((rootLv.cost.W_loc + 4 * rootLv.cost.indOps * 2 ^ Lr +
          4 * rootLv.cost.readTot * 2 ^ Lc : ℕ) : ℝ) := Nat.cast_le.2 hbW
      push_cast at hcast
      exact hcast
    have hallR : (Fintype.card (RootPers D L ⊕ Fin t) : ℝ) =
        5 + (L : ℝ) + (l : ℝ) + (Round.concWork l : ℝ) + Mr + Mc +
        Mr * w0R + Mc * w0R + 6 * nTr0R * w0R + (scrRoot : ℝ) := by
      rw [hcardAll, hcardT]
      push_cast
      ring
    have h3 : 6 * nTr0R * w0R ≤ 6 * S0 * (Mr * w0R) := by
      have h3a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnTr_le (by norm_num : (0 : ℝ) ≤ 6)) hw0_nn
      have h3b := mul_le_mul_of_nonneg_left hw0_le_Mrw (by positivity : 0 ≤ 6 * S0)
      linarith only [h3a, h3b]
    have h7 := linExpr_dom (K := Kw) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
      (a := 1) (b := 1 + 6 * S0) (c := 4) (d' := 1) (e := 1) (f := 4) (g := 205 + C_lin) (h := 1) (i := 1)
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hClin])
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0, hClin]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0]) (by linarith only [hKw_def, hS0, hClin])
      (by linarith only [hKw_def, hS0, hClin])
    rw [hlinEq]
    linarith only [hallR, hconc, hscrR, hMr_le_Mrd, hMc_le_Mcd, h3, hI_Mr, hRT_Mc, hWloc_le, hd1, h7]
  -- 3. Operations + preparation count bound
  have hops_le : ((t + cs.opCount : ℕ) : ℝ) ≤
      Ko1 * linExpr +
      Ko2 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) +
      Ko3 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot)) := by
    have ht_le_wid : (t : ℝ) ≤ (Fintype.card (RootPers D L ⊕ Fin t) : ℝ) := by
      have : t ≤ Fintype.card (RootPers D L ⊕ Fin t) := by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      exact_mod_cast this
    have hmap : cs.opCount = cRaw.opCount := Circ.opCount_map _ _
    have hraw : cRaw.opCount =
        (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length +
        (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length +
        (rootGridPrepAll (scrRoot := scrRoot) rootLv.mat xs).length +
        (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.length +
        (rootLv.build Lr Lc 0 (rootP xs) rootLevWires).opCount +
        (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).reverse.length := by
      simp only [cRaw, rootCirc, Circ.opCount_seq, Circ.opCount_ofList, List.length_append]
      ring
    have hpreL : (rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length ≤
        2 * 2 ^ Lr + 3 := by
      simp only [rootPreBase, List.length_append, length_modeConvG, length_decoder]
      dsimp only [Lr]
      omega
    have hdecCL : (rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length ≤
        2 * 2 ^ Lc := by
      simp only [rootDecC, length_decoder]
      dsimp only [Lc]
      omega
    have hpreLR : ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length : ℝ) ≤
        2 * Mr + 3 := by dsimp only [Mr]; exact_mod_cast hpreL
    have hdecCLR : ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length : ℝ) ≤
        2 * Mc := by dsimp only [Mc]; exact_mod_cast hdecCL
    have hgridL := length_rootGridPrepAll_le (scrRoot := scrRoot) rootLv.mat xs
    have hlogG_pos : 0 < Real.logb 2 (2 + Mc * w0R) := logb_two_add_pos (by positivity)
    have hlogC_pos : 0 < Real.logb 2 (2 + Mc) := logb_two_add_pos (by positivity)
    have hgridL' : ((rootGridPrepAll (scrRoot := scrRoot) rootLv.mat xs).length : ℝ) ≤
        3 * S0 * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
          24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) := by
      have hcastW : ((wLevH SB.bank hl (Depth.kk l + 1) + wLevH SB.bank hl (Depth.kk l + 1) : ℕ) : ℝ) =
          2 * w0R := by push_cast; ring
      rw [hcastW] at hgridL
      have hinner :
          2 * (2 * w0R) + 2 * (Mr + Mc) * w0R + 2 * Mc * w0R +
            24 * (((Mr * w0R) * (Mc * w0R)) / Real.logb 2 (2 + Mc * w0R) + Mc * w0R) ≤
          6 * (Mr * w0R) + 28 * (Mc * w0R) +
            24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) := by
        linarith only [hw0_le_Mrw]
      have hinner_nn : 0 ≤ 6 * (Mr * w0R) + 28 * (Mc * w0R) +
          24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R)) := by positivity
      calc ((rootGridPrepAll (scrRoot := scrRoot) rootLv.mat xs).length : ℝ)
          ≤ (3 * nTr0R) * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
              24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) :=
            hgridL.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
        _ ≤ (3 * S0) * (6 * (Mr * w0R) + 28 * (Mc * w0R) +
              24 * ((Mr * w0R) * (Mc * w0R) / Real.logb 2 (2 + Mc * w0R))) :=
            mul_le_mul_of_nonneg_right (by linarith only [hnTr_le]) hinner_nn
    have hbuildL : ((rootLv.build Lr Lc 0 (rootP xs) rootLevWires).opCount : ℝ) ≤
        C_lin * d + 32 * (Mr * A_max) + 120 * (Mc * R_tot) +
        96 * ((Mr * Mc / Real.logb 2 (2 + Mc)) * (A_max * R_tot)) := by
      have hfac : 0 ≤ Mr * Mc / Real.logb 2 (2 + Mc) := by positivity
      have h3 := mul_le_mul_of_nonneg_right hRP_le hfac
      linarith only [hbG, hGloc_le, hI_Mr, hRT_Mc, h3]
    have hcs_op : (cs.opCount : ℝ) =
        2 * ((rootPreBase (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length : ℝ) +
        2 * ((rootDecC (SB := SB) (D := D) (hl := hl) (L := L) (scrRoot := scrRoot)).length : ℝ) +
        ((rootGridPrepAll (scrRoot := scrRoot) rootLv.mat xs).length : ℝ) +
        ((rootLv.build Lr Lc 0 (rootP xs) rootLevWires).opCount : ℝ) := by
      rw [hmap, hraw, List.length_reverse, List.length_reverse]
      push_cast; ring
    have hlinPart :
        Kw * linExpr + (4 * (Mr * d) + 4 * (Mc * d) + 6 * d) +
        (18 * S0 * (Mr * w0R) + 84 * S0 * (Mc * w0R)) +
        (C_lin * d + 32 * (Mr * A_max) + 120 * (Mc * R_tot)) ≤ Ko1 * linExpr := by
      have hdom := linExpr_dom (K := Ko1 - Kw) hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9
        (a := 4) (b := 18 * S0) (c := 32) (d' := 4) (e := 84 * S0) (f := 120) (g := 6 + C_lin) (h := 0) (i := 0)
        (by linarith only [hKo1_def, hS0, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hClin]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0]) (by linarith only [hKo1_def, hS0, hClin])
        (by linarith only [hKo1_def, hS0, hClin])
      rw [hlinEq]
      linarith only [hdom]
    rw [Nat.cast_add, hcs_op]
    linarith only [ht_le_wid, hwid_le, hpreLR, hdecCLR, hgridL', hbuildL,
      hMr_le_Mrd, hMc_le_Mcd, hd1, hlinPart, hKo2_def, hKo3_def]
  -- Discharge all three inequalities simultaneously via `discharge_three_bounds`.
  have ⟨_, hB1, hB2, hB3⟩ := discharge_three_bounds hC0 hC1 hC2 hKt hKw hKo1 hKo2 hKo3 hl
    hw0_nn hw0_le hA0 le_rfl hR0 le_rfl htof_le hwid_le hops_le
  exact ⟨t, cs, helem, himp, hB1, hB2, hB3⟩

/-! ### Part 6: Height induction and uniform six-counter cost bounds -/

section HeightInduction

/-- Recursive `ElemLevel` family built by height induction from `elemLevel_one` (`H = 1`) and
`elemLevel_succ` (`H → H + 1`) up to height `Depth.kk l + 1`. -/
noncomputable def elemLevel_upto (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1),
      ElemLevel CSF SB hl H hH1 hHk
  | 0, hH1, _ => absurd hH1 (by omega)
  | 1, _, _ => elemLevel_one CSF SB hl
  | H + 2, _, hHk =>
      elemLevel_succ CSF SB hl (by omega) hHk
        (elemLevel_upto CSF SB hl (H + 1) (by omega) (by omega))

lemma elemLevel_upto_one_cost (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    (elemLevel_upto CSF SB hl 1 (by omega) (by omega)).cost = leafLevelCost CSF hl := rfl

lemma elemLevel_upto_succ_cost (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1) :
    (elemLevel_upto CSF SB hl (H + 1) (by omega) hHk).cost =
      packedStepCost CSF SB hl H hH1 hHk
        (elemLevel_upto CSF SB hl H hH1 (by omega)).cost := by
  obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
  rfl

/-- Top-level `ElemLevel` circuit at root height `Depth.kk l + 1`. -/
noncomputable def elemLevel_root (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ElemLevel CSF SB hl (Depth.kk l + 1) (by omega) le_rfl :=
  elemLevel_upto CSF SB hl (Depth.kk l + 1) (by omega) le_rfl

/-- `T_loc`, `W_loc`, and `readTot` are all dominated by `G_loc` at every height `1 ≤ H ≤ kk l + 1`. -/
lemma elemLevel_upto_cost_dom (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1),
      (elemLevel_upto CSF SB hl H hH1 hHk).cost.T_loc ≤
        (elemLevel_upto CSF SB hl H hH1 hHk).cost.G_loc ∧
      (elemLevel_upto CSF SB hl H hH1 hHk).cost.W_loc ≤
        (elemLevel_upto CSF SB hl H hH1 hHk).cost.G_loc ∧
      (elemLevel_upto CSF SB hl H hH1 hHk).cost.readTot ≤
        (elemLevel_upto CSF SB hl H hH1 hHk).cost.G_loc := by
  intro H
  induction H with
  | zero => intro hH1; omega
  | succ H ih =>
    intro hH1 hHk
    rcases Nat.eq_or_lt_of_le (show 1 ≤ H + 1 by omega) with h0 | hpos
    · have hHz : H = 0 := by omega
      subst hHz
      change (leafLevelCost CSF hl).T_loc ≤ (leafLevelCost CSF hl).G_loc ∧
        (leafLevelCost CSF hl).W_loc ≤ (leafLevelCost CSF hl).G_loc ∧
        (leafLevelCost CSF hl).readTot ≤ (leafLevelCost CSF hl).G_loc
      dsimp only [leafLevelCost]
      have hs0 : 1 ≤ 2 ^ Round.hcL l 0 := Nat.one_le_two_pow
      have htL : Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) ≤ leafInterpG l :=
        tL_le_leafInterpG l
      have hKL : Round.KL l ≤ leafInterpG l := by
        unfold leafInterpG
        have h1 : Round.KL l ≤ (17 + 7 * Round.gridExp l + 8 * Depth.bexp l) * Round.KL l :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hr0 : (CSF.fam l).r 0 ≤ CSF.C_seed * (l + 1) ^ 4 := by
        have h1 := CSF.r_le hl 0 (by omega)
        have h2 : (l + 1) ^ 3 ≤ (l + 1) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have h2seed : 2 * CSF.C_seed * (l + 1) ^ 4 = 2 * (CSF.C_seed * (l + 1) ^ 4) := by ring
      set wn0 := Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0))
      set Wbody := 360 * wLeaf hl + 9 * leafInterpG l +
          272 * Round.hcL l 0 + 24 * Round.jcL l 0 + 48 * wn0 + 1537
      refine ⟨?_, ?_, ?_⟩
      · have hmul := Nat.mul_le_mul_left (2 ^ Round.hcL l 0) (show
            48 * wLeaf hl + 3 * leafInterpG l + 50 * Round.hcL l 0 + 6 * Round.jcL l 0 +
              16 * wn0 + 362 ≤ Wbody by
            have a1 : 48 * wLeaf hl ≤ 360 * wLeaf hl := Nat.mul_le_mul_right _ (by norm_num)
            have a2 : 3 * leafInterpG l ≤ 9 * leafInterpG l := Nat.mul_le_mul_right _ (by norm_num)
            have a3 : 50 * Round.hcL l 0 ≤ 272 * Round.hcL l 0 := Nat.mul_le_mul_right _ (by norm_num)
            have a4 : 6 * Round.jcL l 0 ≤ 24 * Round.jcL l 0 := Nat.mul_le_mul_right _ (by norm_num)
            have a5 : 16 * wn0 ≤ 48 * wn0 := Nat.mul_le_mul_right _ (by norm_num)
            dsimp only [Wbody]
            linarith only [a1, a2, a3, a4, a5])
        linarith only [hmul]
      · have h1 : Wbody ≤ 2 ^ Round.hcL l 0 * Wbody := Nat.le_mul_of_pos_left _ hs0
        have h2 : Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) +
            5 * wLeaf hl + 2 * wn0 + 4 * Round.hcL l 0 + 59 ≤ Wbody := by
          have hKLtL : Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) ≤
              9 * leafInterpG l := by linarith only [hKL, htL]
          have hw5 : 5 * wLeaf hl ≤ 360 * wLeaf hl := Nat.mul_le_mul_right _ (by norm_num)
          have hwn2 : 2 * wn0 ≤ 48 * wn0 := Nat.mul_le_mul_right _ (by norm_num)
          have hhc4 : 4 * Round.hcL l 0 ≤ 272 * Round.hcL l 0 := Nat.mul_le_mul_right _ (by norm_num)
          dsimp only [Wbody]
          linarith only [hKLtL, hw5, hwn2, hhc4]
        calc Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) +
              5 * wLeaf hl + 2 * wn0 + 4 * Round.hcL l 0 +
              2 * CSF.C_seed * (l + 1) ^ 4 + 59
            = (Round.KL l + Micro.tL (Depth.bexp l) (Round.gridExp l) (Round.KL l) +
                5 * wLeaf hl + 2 * wn0 + 4 * Round.hcL l 0 + 59) +
              2 * CSF.C_seed * (l + 1) ^ 4 := by ring
          _ ≤ 2 ^ Round.hcL l 0 * Wbody + 2 * CSF.C_seed * (l + 1) ^ 4 :=
              Nat.add_le_add_right (h2.trans h1) _
          _ ≤ 2 ^ Round.hcL l 0 * Wbody + 2 * CSF.C_seed * (l + 1) ^ 4 + 88 := Nat.le_add_right _ _
      · have h1 : 21 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) =
            2 ^ Round.hcL l 0 * (42 * wLeaf hl + 21) := by ring
        have hmul := Nat.mul_le_mul_left (2 ^ Round.hcL l 0) (show
            42 * wLeaf hl + 21 ≤ Wbody by dsimp only [Wbody]; omega)
        omega
    · have hH : 1 ≤ H := by omega
      obtain ⟨ihT, ihW, ihRT⟩ := ih hH (by omega)
      rw [elemLevel_upto_succ_cost CSF SB hl hH hHk]
      set c := (elemLevel_upto CSF SB hl H hH (by omega)).cost
      dsimp only [packedStepCost]
      have hs : 1 ≤ 2 ^ Round.hcL l H := Nat.one_le_two_pow
      have hM : 1 ≤ Mgrp l (Depth.kk l - H) := Mgrp_pos _ _
      have hrH : (CSF.fam l).r H ≤ CSF.C_seed * (l + 1) ^ 4 := by
        have h1 := CSF.r_le hl H (by omega)
        have h2 : (l + 1) ^ 3 ≤ (l + 1) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by norm_num)
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have h2seed : 2 * CSF.C_seed * (l + 1) ^ 4 = 2 * (CSF.C_seed * (l + 1) ^ 4) := by ring
      set w := wLevH SB.bank hl (H + 1)
      set wn := Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H))
      set bigA := c.G_loc + 4 * Mgrp l (Depth.kk l - H) + 40 * qSz l (Depth.kk l - H) ^ 2 +
        (132 + 36 * SB.C_anc) * w +
        6 * SB.C_anc * (SB.bank hl (Depth.kk l - H) (by omega)).Rb * Mgrp l (Depth.kk l - H)
      set bigB := 272 * Round.hcL l H + 24 * Round.jcL l H + 48 * wn + 1546
      have hw1 : (14 + 4 * SB.C_anc) * w ≤ (132 + 36 * SB.C_anc) * w :=
        Nat.mul_le_mul_right w (by omega)
      have hw2 : (14 + SB.C_anc) * w ≤ (132 + 36 * SB.C_anc) * w :=
        Nat.mul_le_mul_right w (by omega)
      have hw3 : 6 * w ≤ (132 + 36 * SB.C_anc) * w :=
        Nat.mul_le_mul_right w (by omega)
      refine ⟨?_, ?_, ?_⟩
      · have hA := Nat.mul_le_mul_left (3 * 2 ^ Round.hcL l H) (show
            c.T_loc + 2 * Mgrp l (Depth.kk l - H) + 2 * qSz l (Depth.kk l - H) ^ 2 +
              (14 + 4 * SB.C_anc) * w ≤ bigA by dsimp only [bigA]; omega)
        have hB := Nat.mul_le_mul_left (2 ^ Round.hcL l H) (show
            50 * Round.hcL l H + 6 * Round.jcL l H + 16 * wn + 350 ≤ bigB by
            dsimp only [bigB]; omega)
        omega
      · have h3s : 1 ≤ 3 * 2 ^ Round.hcL l H := by omega
        have hA : bigA ≤ 3 * 2 ^ Round.hcL l H * bigA := Nat.le_mul_of_pos_left _ h3s
        have hB : bigB ≤ 2 ^ Round.hcL l H * bigB := Nat.le_mul_of_pos_left _ hs
        have hA0 : c.W_loc + Mgrp l (Depth.kk l - H) + 5 * qSz l (Depth.kk l - H) ^ 2 +
            (14 + SB.C_anc) * w ≤ bigA := by dsimp only [bigA]; omega
        have hB0 : 2 * wn + 4 * Round.hcL l H ≤ bigB := by dsimp only [bigB]; omega
        omega
      · have hA := Nat.mul_le_mul_left (3 * 2 ^ Round.hcL l H) (show
            c.readTot + 6 * w + 4 ≤ bigA by dsimp only [bigA]; omega)
        omega

/-- Exact `indOps` identity: `(cost H).indOps + 1 = indRec l H`. -/
lemma elemLevel_upto_indOps (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1),
      (elemLevel_upto CSF SB hl H hH1 hHk).cost.indOps + 1 = indRec l H := by
  intro H
  induction H with
  | zero => intro hH1; omega
  | succ H ih =>
    intro hH1 hHk
    rcases Nat.eq_or_lt_of_le (show 1 ≤ H + 1 by omega) with h0 | hpos
    · have hHz : H = 0 := by omega
      subst hHz
      rfl
    · have hH : 1 ≤ H := by omega
      rw [elemLevel_upto_succ_cost CSF SB hl hH hHk]
      exact packedStepCost_indOps_eq_indRec CSF SB hl hH hHk (ih hH (by omega))

/-- Uniform root `indOps` bound via `WorkBounds.indVol_le`. -/
lemma elemLevel_root_indOps_le (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ((elemLevel_root CSF SB hl).cost.indOps : ℝ) ≤
      16 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) := by
  have h := elemLevel_upto_indOps CSF SB hl (Depth.kk l + 1) (by omega) le_rfl
  have hle : (elemLevel_root CSF SB hl).cost.indOps ≤ indRec l (Depth.kk l + 1) := by
    change (elemLevel_upto CSF SB hl (Depth.kk l + 1) (by omega) le_rfl).cost.indOps ≤ _
    omega
  exact (Nat.cast_le.2 hle).trans (indVol_le hl)

/-- Inductive `readProd` bound in terms of `readTot` at every height `1 ≤ H ≤ kk l + 1`. -/
lemma elemLevel_upto_readProd (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1),
      (elemLevel_upto CSF SB hl H hH1 hHk).cost.readProd ≤
        2 * (2 ^ (H - 1) * 2 ^ (2 * (Depth.LL l - Depth.pre l (Depth.kk l + 1 - H)))) *
          (elemLevel_upto CSF SB hl H hH1 hHk).cost.readTot := by
  intro H
  induction H with
  | zero => intro hH1; omega
  | succ H ih =>
    intro hH1 hHk
    rcases Nat.eq_or_lt_of_le (show 1 ≤ H + 1 by omega) with h0 | hpos
    · have hHz : H = 0 := by omega
      subst hHz
      simp only [Nat.zero_add, Nat.sub_self, Nat.add_sub_cancel, Depth.pre_kk hl, pow_zero,
        Nat.mul_zero, mul_one]
      change (leafLevelCost CSF hl).readProd ≤ 2 * (leafLevelCost CSF hl).readTot
      dsimp only [leafLevelCost]
      have h1 : 36 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) ≤
          42 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      have h2 : 2 * (21 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) + 2 * ((CSF.fam l).r 0 + 2)) =
          42 * 2 ^ Round.hcL l 0 * (2 * wLeaf hl + 1) + 4 * (CSF.fam l).r 0 + 8 := by ring
      omega
    · have hH : 1 ≤ H := by omega
      have hih := ih hH (by omega)
      rw [elemLevel_upto_succ_cost CSF SB hl hH hHk]
      set c := (elemLevel_upto CSF SB hl H hH (by omega)).cost
      set M := 2 ^ (H - 1) * 2 ^ (2 * (Depth.LL l - Depth.pre l (Depth.kk l + 1 - H)))
      set M' := 2 ^ (H + 1 - 1) * 2 ^ (2 * (Depth.LL l - Depth.pre l (Depth.kk l + 1 - (H + 1))))
      have hlt : Depth.kk l - H < Depth.kk l := by omega
      have hpre1 : Depth.pre l (Depth.kk l - H) ≤ Depth.pre l (Depth.kk l - H + 1) :=
        Depth.pre_mono l (Nat.le_succ _)
      have hpre2 : Depth.pre l (Depth.kk l - H + 1) ≤ Depth.LL l := by
        rw [← Depth.pre_kk hl]; exact Depth.pre_mono l (by omega)
      have hu : Depth.uu l (Depth.kk l - H) =
          Depth.pre l (Depth.kk l - H + 1) - Depth.pre l (Depth.kk l - H) := by
        unfold Depth.uu; rw [if_pos hlt]
      have hexp : Depth.uu l (Depth.kk l - H) + (Depth.LL l - Depth.pre l (Depth.kk l + 1 - H)) =
          Depth.LL l - Depth.pre l (Depth.kk l + 1 - (H + 1)) := by
        have e1 : Depth.kk l + 1 - H = Depth.kk l - H + 1 := by omega
        have e2 : Depth.kk l + 1 - (H + 1) = Depth.kk l - H := by omega
        rw [e1, e2, hu]; omega
      have hM'_eq : M' = 2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * M := by
        dsimp only [M', M]
        have hpowH : 2 ^ (H + 1 - 1) = 2 * 2 ^ (H - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ' 2 (H - 1), show H - 1 + 1 = H by omega]
        rw [hpowH, ← hexp, Nat.mul_add, pow_add]
        ring
      have hM'_pos : 1 ≤ M' := Nat.succ_le_of_lt (by dsimp only [M']; positivity)
      have hs : 1 ≤ 2 ^ Round.hcL l H := Nat.one_le_two_pow
      dsimp only [packedStepCost]
      have hterm1 : 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * c.readProd ≤
          2 * M' * (3 * 2 ^ Round.hcL l H * c.readTot) := by
        calc 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * c.readProd
            ≤ 6 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * (2 * M * c.readTot) :=
              Nat.mul_le_mul_left _ hih
          _ = 2 * (2 * 2 ^ (2 * Depth.uu l (Depth.kk l - H)) * M) * (3 * 1 * c.readTot) := by ring
          _ = 2 * M' * (3 * 1 * c.readTot) := by rw [← hM'_eq]
          _ ≤ 2 * M' * (3 * 2 ^ Round.hcL l H * c.readTot) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hs))
      have hterm2 : 18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) +
            4 * (CSF.fam l).r H ≤
          2 * M' * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
            2 * ((CSF.fam l).r H + 2)) := by
        have hlin : 18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) +
              4 * (CSF.fam l).r H ≤
            2 * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
              2 * ((CSF.fam l).r H + 2)) := by
          have e1 : 18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) =
              36 * (2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1)) + 18 * 2 ^ Round.hcL l H := by
            ring
          have e2 : 2 * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
              2 * ((CSF.fam l).r H + 2)) =
              36 * (2 ^ Round.hcL l H * wLevH SB.bank hl (H + 1)) + 24 * 2 ^ Round.hcL l H +
                4 * (CSF.fam l).r H + 8 := by ring
          omega
        calc 18 * 2 ^ Round.hcL l H * (2 * wLevH SB.bank hl (H + 1) + 1) + 4 * (CSF.fam l).r H
            ≤ 2 * 1 * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
                2 * ((CSF.fam l).r H + 2)) := by simpa using hlin
          _ ≤ 2 * M' * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
                2 * ((CSF.fam l).r H + 2)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM'_pos)
      have hdist :
          2 * M' * (3 * 2 ^ Round.hcL l H * c.readTot) +
          2 * M' * (3 * 2 ^ Round.hcL l H * (6 * wLevH SB.bank hl (H + 1) + 4) +
            2 * ((CSF.fam l).r H + 2)) =
          2 * M' * (3 * 2 ^ Round.hcL l H * (c.readTot + 6 * wLevH SB.bank hl (H + 1) + 4) +
            2 * ((CSF.fam l).r H + 2)) := by ring
      omega

/-- Root `readProd` bound in terms of root `readTot`. -/
lemma elemLevel_root_readProd_le (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ((elemLevel_root CSF SB hl).cost.readProd : ℝ) ≤
      2 * ((l : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL l) *
        ((elemLevel_root CSF SB hl).cost.readTot : ℝ) := by
  have h := elemLevel_upto_readProd CSF SB hl (Depth.kk l + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel, Nat.sub_self, Depth.pre_zero, Nat.sub_zero] at h
  have h2k : 2 ^ Depth.kk l ≤ (l + 1) ^ 4 :=
    (Depth.two_pow_kk_le l).trans (by
      calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
        _ ≤ (l + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num))
  have hnat : (elemLevel_root CSF SB hl).cost.readProd ≤
      2 * (l + 1) ^ 4 * 2 ^ (2 * Depth.LL l) * (elemLevel_root CSF SB hl).cost.readTot := by
    have hmul : 2 * (2 ^ Depth.kk l * 2 ^ (2 * Depth.LL l)) *
          (elemLevel_root CSF SB hl).cost.readTot ≤
        2 * ((l + 1) ^ 4 * 2 ^ (2 * Depth.LL l)) *
          (elemLevel_root CSF SB hl).cost.readTot :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h2k))
    have h1 := h.trans hmul
    have hrw : 2 * ((l + 1) ^ 4 * 2 ^ (2 * Depth.LL l)) *
        (elemLevel_root CSF SB hl).cost.readTot =
      2 * (l + 1) ^ 4 * 2 ^ (2 * Depth.LL l) * (elemLevel_root CSF SB hl).cost.readTot := by ring
    rwa [hrw] at h1
  exact_mod_cast hnat

/-! #### Linear unfolding and uniform `O(2^l)` bound on root `G_loc` -/

/-- Additive `G_loc` contribution at depth `j < Depth.kk l` (corresponding to height `H = kk l - j`). -/
noncomputable def depthAddG (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) (j : ℕ) : ℕ :=
  if hj : j < Depth.kk l then
    let H := Depth.kk l - j
    3 * 2 ^ Depth.ff (Depth.uu l j) *
      (4 * Mgrp l j + 40 * qSz l j ^ 2 +
        (132 + 36 * SB.C_anc) * wDepth SB.bank hl j +
        6 * SB.C_anc * (SB.bank hl j hj).Rb * Mgrp l j) +
    2 ^ Depth.ff (Depth.uu l j) *
      (272 * Round.hcL l H + 24 * Round.jcL l H +
        48 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 1546) +
    2 * CSF.C_seed * (l + 1) ^ 4 + 88
  else 0

lemma packedStepCost_G_loc_eq (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) {H : ℕ} (hH1 : 1 ≤ H) (hHk : H + 1 ≤ Depth.kk l + 1)
    (c : LevelCost) :
    (packedStepCost CSF SB hl H hH1 hHk c).G_loc =
      3 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l - H)) * c.G_loc +
      depthAddG CSF SB hl (Depth.kk l - H) := by
  have hj : Depth.kk l - H < Depth.kk l := by omega
  have hH_eq : Depth.kk l - (Depth.kk l - H) = H := by omega
  rw [packedStepCost_G_loc, depthAddG, dif_pos hj, wLevH_succ_eq_wDepth SB.bank hl (by omega)]
  dsimp only
  rw [hH_eq]
  ring

/-- Exact unfolding of `E l (kk l + 1 - H) * (cost H).G_loc` over `Finset.Ico`. -/
lemma elemLevel_upto_G_loc_unfold (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    ∀ (H : ℕ) (hH1 : 1 ≤ H) (hHk : H ≤ Depth.kk l + 1),
      E l (Depth.kk l + 1 - H) * (elemLevel_upto CSF SB hl H hH1 hHk).cost.G_loc =
        E l (Depth.kk l) * (leafLevelCost CSF hl).G_loc +
        ∑ j ∈ Finset.Ico (Depth.kk l + 1 - H) (Depth.kk l),
          E l j * depthAddG CSF SB hl j := by
  intro H
  induction H with
  | zero => intro hH1; omega
  | succ H ih =>
    intro hH1 hHk
    rcases Nat.eq_or_lt_of_le (show 1 ≤ H + 1 by omega) with h0 | hpos
    · have hHz : H = 0 := by omega
      subst hHz
      simp [elemLevel_upto_one_cost]
    · have hH : 1 ≤ H := by omega
      have hih := ih hH (by omega)
      rw [elemLevel_upto_succ_cost CSF SB hl hH hHk, packedStepCost_G_loc_eq CSF SB hl hH hHk]
      set j := Depth.kk l - H
      have hj1 : Depth.kk l + 1 - (H + 1) = j := by omega
      have hj2 : Depth.kk l + 1 - H = j + 1 := by omega
      have hjlt : j < Depth.kk l := by omega
      rw [hj1]
      rw [hj2] at hih
      have hIco : Finset.Ico j (Depth.kk l) = insert j (Finset.Ico (j + 1) (Depth.kk l)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : j ∉ Finset.Ico (j + 1) (Depth.kk l) := by simp
      calc E l j * (3 * 2 ^ Depth.ff (Depth.uu l j) *
              (elemLevel_upto CSF SB hl H hH (by omega)).cost.G_loc +
              depthAddG CSF SB hl j)
          = (E l j * (3 * 2 ^ Depth.ff (Depth.uu l j))) *
              (elemLevel_upto CSF SB hl H hH (by omega)).cost.G_loc +
            E l j * depthAddG CSF SB hl j := by ring
        _ = E l (j + 1) * (elemLevel_upto CSF SB hl H hH (by omega)).cost.G_loc +
            E l j * depthAddG CSF SB hl j := by rw [← E_succ l j]
        _ = (E l (Depth.kk l) * (leafLevelCost CSF hl).G_loc +
              ∑ i ∈ Finset.Ico (j + 1) (Depth.kk l), E l i * depthAddG CSF SB hl i) +
            E l j * depthAddG CSF SB hl j := by rw [hih]
        _ = E l (Depth.kk l) * (leafLevelCost CSF hl).G_loc +
            (E l j * depthAddG CSF SB hl j +
              ∑ i ∈ Finset.Ico (j + 1) (Depth.kk l), E l i * depthAddG CSF SB hl i) := by ring
        _ = E l (Depth.kk l) * (leafLevelCost CSF hl).G_loc +
            ∑ i ∈ Finset.Ico j (Depth.kk l), E l i * depthAddG CSF SB hl i := by
            rw [hIco, Finset.sum_insert hnot]

lemma elemLevel_root_G_loc_eq (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    {l : ℕ} (hl : 4095 ≤ l) :
    (elemLevel_root CSF SB hl).cost.G_loc =
      E l (Depth.kk l) * (leafLevelCost CSF hl).G_loc +
      ∑ j ∈ Finset.range (Depth.kk l), E l j * depthAddG CSF SB hl j := by
  have h := elemLevel_upto_G_loc_unfold CSF SB hl (Depth.kk l + 1) (by omega) le_rfl
  simpa [elemLevel_root, E_zero, Nat.Ico_zero_eq_range] using h

private lemma E_mono (l : ℕ) {a b : ℕ} (hab : a ≤ b) : E l a ≤ E l b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [E_succ]
    have h1 : 0 < 3 * 2 ^ Depth.ff (Depth.uu l m) := by positivity
    exact ih.trans (Nat.le_mul_of_pos_right _ h1)

private lemma kk_le_l (l : ℕ) : Depth.kk l ≤ l := by
  have h1 : Depth.kk l < 2 ^ Depth.kk l := Nat.lt_two_pow_self
  have h2 := Depth.two_pow_kk_le l
  omega

private lemma hcL_add_jcL_le_l {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l) :
    Round.hcL l h + Round.jcL l h ≤ l := by
  rw [Round.hc_add_jc hl h]
  exact uu_le_l hl (by omega)

private lemma card_WN_le {l : ℕ} (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ Depth.kk l) :
    Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) ≤ 70 * (l + 1) := by
  have hcard : Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) =
      3 + Round.hcL l h + Round.jcL l h +
        Fintype.card (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h) := by
    simp only [Prog.WN, Prog.WQ, Prog.FW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have hww := Round.card_WW4_le (Round.gridExp l) (Round.hcL l) (Round.jcL l) h
  have hsub : ∑ i ∈ Finset.range h, (2 * (Round.hcL l i + Round.jcL l i) + 10) ≤
      ∑ i ∈ Finset.range (Depth.kk l + 1), (2 * (Round.hcL l i + Round.jcL l i) + 10) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hsum : ∑ i ∈ Finset.range (Depth.kk l + 1), (2 * (Round.hcL l i + Round.jcL l i) + 10) ≤
      2 * l + 10 * (Depth.kk l + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := Round.sum_hcjc hl
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  have hgrid := Round.gridExp_le hl
  have hkk := kk_le_l l
  have hhj := hcL_add_jcL_le_l hl hh
  omega

private lemma leafInterpG_le {l : ℕ} (hl : 4095 ≤ l) :
    leafInterpG l ≤ 600000 * (l + 1) ^ 11 := by
  have hkk := kk_le_l l
  have hgrid0 := Round.gridExp_le hl
  have hgrid : Round.gridExp l ≤ 51 * (l + 1) := by omega
  have hb0 := Depth.bexp_lt hl
  have hb : Depth.bexp l ≤ l + 1 := by omega
  have hpowB := Depth.pow_bexp_le l
  have hKL : Round.KL l ≤ 84 * (l + 1) ^ 10 := by
    unfold Round.KL
    calc 21 * (2 ^ Depth.bexp l) ^ 2
        ≤ 21 * (2 * (l + 1) ^ 5) ^ 2 := Nat.mul_le_mul_left 21 (Nat.pow_le_pow_left hpowB 2)
      _ = 84 * (l + 1) ^ 10 := by ring
  have hlin : 17 + 7 * Round.gridExp l + 8 * Depth.bexp l ≤ 366 * (l + 1) := by omega
  have hprod : (17 + 7 * Round.gridExp l + 8 * Depth.bexp l) * Round.KL l ≤
      30744 * (l + 1) ^ 11 := by
    calc (17 + 7 * Round.gridExp l + 8 * Depth.bexp l) * Round.KL l
        ≤ (366 * (l + 1)) * (84 * (l + 1) ^ 10) := Nat.mul_le_mul hlin hKL
      _ = 30744 * (l + 1) ^ 11 := by ring
  have h1 : l + 1 ≤ (l + 1) ^ 11 := by
    calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
      _ ≤ (l + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold leafInterpG
  omega

private lemma qSz_sq_le {l j : ℕ} (hl : 4095 ≤ l) (hj : j ≤ Depth.kk l) :
    qSz l j ^ 2 ≤ 4 * (l + 1) ^ 4 := by
  have hq : qSz l j ≤ 2 * (l + 1) ^ 2 := by
    have h1 := (qSz_lt_two_mul_uu_sq hl hj).le
    have h2 : Depth.uu l j ≤ l + 1 := (uu_le_l hl hj).trans (Nat.le_succ l)
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2))
  calc qSz l j ^ 2 ≤ (2 * (l + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hq 2
    _ = 4 * (l + 1) ^ 4 := by ring

private lemma wDepth_term_le_B (SB : ScheduleBanks) {l j : ℕ} (hl : 4095 ≤ l)
    (hj : j < Depth.kk l) :
    (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (wDepth SB.bank hl j : ℝ) ≤
      3 * Real.sqrt SB.C_A * B l j := by
  have hw := SB.wDepth_mul_sqrt_nTr_le hl hj.le
  rw [nTrDepth_of_lt hj] at hw
  have hcast : ((2 ^ Depth.ff (Depth.uu l j) : ℕ) : ℝ) = (2 : ℝ) ^ Depth.ff (Depth.uu l j) := by
    push_cast; rfl
  rw [hcast] at hw
  have hsq : Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
      Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) =
      3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j) := Real.mul_self_sqrt (by positivity)
  have hsqrt3 : Real.sqrt 3 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hsplit : Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) =
      Real.sqrt 3 * Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j)) :=
    Real.sqrt_mul (by norm_num) _
  have hstep : (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (wDepth SB.bank hl j : ℝ) ≤
      3 * Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j *
        Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j)) := by
    calc (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (wDepth SB.bank hl j : ℝ)
        = (wDepth SB.bank hl j : ℝ) * Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
            Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) := by
          rw [mul_assoc (wDepth SB.bank hl j : ℝ), hsq, mul_comm]
      _ ≤ (Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j) *
            Real.sqrt (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) :=
          mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)
      _ = Real.sqrt 3 * (Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j *
            Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j))) := by rw [hsplit]; ring
      _ ≤ 3 * (Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j *
            Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j))) :=
          mul_le_mul_of_nonneg_right hsqrt3 (by positivity)
      _ = 3 * Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j *
            Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j)) := by ring
  unfold B
  calc (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (wDepth SB.bank hl j : ℝ)
      = (E l j : ℝ) * ((3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (wDepth SB.bank hl j : ℝ)) := by
        ring
    _ ≤ (E l j : ℝ) * (3 * Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l j *
          Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j))) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
    _ = 3 * Real.sqrt SB.C_A * ((E l j : ℝ) * (2 : ℝ) ^ Depth.zexp l j *
          Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l j))) := by ring

private lemma wLeaf_term_le_B (SB : ScheduleBanks) {l : ℕ} (hl : 4095 ≤ l) :
    (E l (Depth.kk l) : ℝ) * ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) * (wLeaf hl : ℝ) ≤
      Real.sqrt SB.C_A * B l (Depth.kk l) := by
  have hw := SB.wDepth_mul_sqrt_nTr_le hl le_rfl
  rw [wDepth_kk, nTrDepth_kk] at hw
  have hle : Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) ≤
      Real.sqrt (3 * ((2 * 2 ^ Depth.ff (Depth.uu l (Depth.kk l)) : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) by positivity]
  have hw' : (wLeaf hl : ℝ) * Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) ≤
      Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l (Depth.kk l) :=
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans hw
  have hsq : Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) *
      Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) =
      (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) := Real.mul_self_sqrt (by positivity)
  unfold B
  calc (E l (Depth.kk l) : ℝ) * ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) * (wLeaf hl : ℝ)
      = (E l (Depth.kk l) : ℝ) *
          ((wLeaf hl : ℝ) * Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)))) *
          Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) := by
        have hr : (E l (Depth.kk l) : ℝ) *
            ((wLeaf hl : ℝ) * Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)))) *
            Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) =
          (E l (Depth.kk l) : ℝ) *
            (Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) *
              Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)))) *
            (wLeaf hl : ℝ) := by ring
        rw [hr, hsq]
    _ ≤ (E l (Depth.kk l) : ℝ) *
          (Real.sqrt SB.C_A * (2 : ℝ) ^ Depth.zexp l (Depth.kk l)) *
          Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt SB.C_A * ((E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.zexp l (Depth.kk l) *
          Real.sqrt ((2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)))) := by ring

private lemma Mgrp_le_pow (l j : ℕ) :
    (Mgrp l j : ℝ) ≤ (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) := by
  have hnat : Mgrp l j ≤ 2 ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) := by
    unfold Mgrp gExp
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  exact_mod_cast hnat

private lemma Rb_mul_Mgrp_le_routingTerm (SB : ScheduleBanks) {l j : ℕ} (hl : 4095 ≤ l)
    (hj : j < Depth.kk l) :
    (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
        (((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ)) ≤
      SB.C_rb * routingTerm l j := by
  have hRb := SB.Rb_le hl j hj
  have hM := Mgrp_le_pow l j
  have hEv_le : (hEv l j : ℝ) ≤
      4 * (2 * ((Depth.uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ Depth.ff (Depth.uu l (j + 1)) := by
    have hnat : hEv l j ≤
        4 * (2 * Depth.uu l j ^ 2) ^ 2 * 2 ^ Depth.ff (Depth.uu l (j + 1)) := by
      have hu : 36 ≤ Depth.uu l j := (Depth.ratios hl).le j hj.le
      have hq2 : 2 ≤ qSz l j := by
        have := uu_sq_le_qSz l j; nlinarith
      have hquad : qSz l j * qSz l j + (qSz l j + qSz l j) ≤ 2 * (qSz l j * qSz l j) := by
        have : 2 * qSz l j ≤ qSz l j * qSz l j := Nat.mul_le_mul_right _ hq2
        omega
      have hqle : qSz l j ≤ 2 * Depth.uu l j ^ 2 := (qSz_lt_two_mul_uu_sq hl hj.le).le
      have hqsq : qSz l j * qSz l j ≤ (2 * Depth.uu l j ^ 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hqle hqle
      calc hEv l j = Htr l j * (qSz l j * qSz l j + (qSz l j + qSz l j)) := rfl
        _ ≤ (2 * 2 ^ Depth.ff (Depth.uu l (j + 1))) * (2 * (2 * Depth.uu l j ^ 2) ^ 2) :=
            Nat.mul_le_mul (Htr_le_two_pow l j) (hquad.trans (Nat.mul_le_mul_left 2 hqsq))
        _ = 4 * (2 * Depth.uu l j ^ 2) ^ 2 * 2 ^ Depth.ff (Depth.uu l (j + 1)) := by ring
    exact_mod_cast hnat
  have hsqrt : Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ)) ≤
      Real.sqrt ((2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) *
        (4 * (2 * ((Depth.uu l j : ℝ) ^ 2)) ^ 2 * (2 : ℝ) ^ Depth.ff (Depth.uu l (j + 1)))) :=
    Real.sqrt_le_sqrt (mul_le_mul hM hEv_le (Nat.cast_nonneg _) (by positivity))
  have hEsucc : (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) = (E l (j + 1) : ℝ) := by
    rw [E_succ]; push_cast; rfl
  have hCrb : 0 ≤ SB.C_rb := zero_le_one.trans SB.one_le_C_rb
  rw [hEsucc]
  unfold routingTerm
  calc (E l (j + 1) : ℝ) * (((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ))
      ≤ (E l (j + 1) : ℝ) *
          ((SB.C_rb * Real.sqrt ((Mgrp l j : ℝ) * (hEv l j : ℝ))) *
            (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hRb hM (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    _ ≤ (E l (j + 1) : ℝ) *
          ((SB.C_rb * Real.sqrt ((2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) *
              (4 * (2 * ((Depth.uu l j : ℝ) ^ 2)) ^ 2 *
                (2 : ℝ) ^ Depth.ff (Depth.uu l (j + 1))))) *
            (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) := by
        gcongr
    _ = SB.C_rb * ((E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) *
          Real.sqrt ((2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j)) *
            (4 * (2 * ((Depth.uu l j : ℝ) ^ 2)) ^ 2 *
              (2 : ℝ) ^ Depth.ff (Depth.uu l (j + 1))))) := by ring

/-- **Uniform `O(2^l)` bound on root `G_loc`** across all `4095 ≤ l`. -/
theorem elemLevel_root_G_loc_le (CSF : CoherentSeedFam) (SB : ScheduleBanks) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ {l : ℕ} (hl : 4095 ≤ l),
      ((elemLevel_root CSF SB hl).cost.G_loc : ℝ) ≤ C_G * (2 : ℝ) ^ l := by
  obtain ⟨C_B, hCB, hBsum⟩ := sum_B_le
  obtain ⟨C_M1, hCM1, hMsum⟩ := routing_M_sum_le
  obtain ⟨C_M2, hCM2, hRsum⟩ := routing_cnot_sum_le
  obtain ⟨C_E, hCE, hEsum⟩ := E_succ_poly_le
  set cB : ℝ := (396 + 108 * (SB.C_anc : ℝ)) * Real.sqrt SB.C_A
  set cR : ℝ := 6 * (SB.C_anc : ℝ) * SB.C_rb
  set cP : ℝ := 5505600 + 4 * (CSF.C_seed : ℝ)
  set C_G : ℝ := cB * C_B + 4 * C_M1 + cR * C_M2 + cP * C_E
  have hCrb : 0 ≤ SB.C_rb := zero_le_one.trans SB.one_le_C_rb
  have hcB_nn : 0 ≤ cB := by dsimp only [cB]; positivity
  have hcR_nn : 0 ≤ cR := by dsimp only [cR]; positivity
  have hcP_nn : 0 ≤ cP := by dsimp only [cP]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  refine ⟨C_G, hCG_nn, fun {l} hl => ?_⟩
  have hEq : ((elemLevel_root CSF SB hl).cost.G_loc : ℝ) =
      (E l (Depth.kk l) : ℝ) * ((leafLevelCost CSF hl).G_loc : ℝ) +
      ∑ j ∈ Finset.range (Depth.kk l), (E l j : ℝ) * (depthAddG CSF SB hl j : ℝ) := by
    have hnat := elemLevel_root_G_loc_eq CSF SB hl
    exact_mod_cast hnat
  have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hpow4_15 : ((l : ℝ) + 1) ^ 4 ≤ ((l : ℝ) + 1) ^ 15 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  have hpow5_15 : ((l : ℝ) + 1) ^ 5 ≤ ((l : ℝ) + 1) ^ 15 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  have hpow11_15 : ((l : ℝ) + 1) ^ 11 ≤ ((l : ℝ) + 1) ^ 15 :=
    pow_le_pow_right₀ hl1 (by norm_num)
  have hpow1_4 : (l : ℝ) + 1 ≤ ((l : ℝ) + 1) ^ 4 := by
    calc (l : ℝ) + 1 = ((l : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((l : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  have hpow1_11 : (l : ℝ) + 1 ≤ ((l : ℝ) + 1) ^ 11 := by
    calc (l : ℝ) + 1 = ((l : ℝ) + 1) ^ 1 := (pow_one _).symm
      _ ≤ ((l : ℝ) + 1) ^ 11 := pow_le_pow_right₀ hl1 (by norm_num)
  -- Bound each internal depth `j < kk l`.
  have hterm : ∀ j ∈ Finset.range (Depth.kk l),
      (E l j : ℝ) * (depthAddG CSF SB hl j : ℝ) ≤
        cB * B l j +
        4 * ((E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) +
        cR * routingTerm l j +
        (5450 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by
    intro j hj_mem
    have hj : j < Depth.kk l := Finset.mem_range.1 hj_mem
    set H := Depth.kk l - j
    have hHle : H ≤ Depth.kk l := Nat.sub_le _ _
    have hEj1 : (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) = (E l (j + 1) : ℝ) := by
      rw [E_succ]; push_cast; rfl
    have hE_le1 : (E l (j + 1) : ℝ) ≤ (E l (Depth.kk l + 1) : ℝ) :=
      Nat.cast_le.2 (E_mono l (by omega))
    have hE_le0 : (E l j : ℝ) ≤ (E l (Depth.kk l + 1) : ℝ) :=
      Nat.cast_le.2 (E_mono l (by omega))
    have hEs_le : (E l j : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l j) ≤ (E l (Depth.kk l + 1) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (E l j : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l j) := by positivity
      linarith only [hEj1, hE_le1, hnn]
    have hM_term :
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (4 * (Mgrp l j : ℝ)) ≤
        4 * ((E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) := by
      rw [hEj1]
      have hM := Mgrp_le_pow l j
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 4))
        (Nat.cast_nonneg (α := ℝ) (E l (j + 1)))
      linarith only [hmul]
    have hq_term :
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (40 * (qSz l j : ℝ) ^ 2) ≤
        160 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by
      rw [hEj1]
      have hq : (qSz l j : ℝ) ^ 2 ≤ 4 * ((l : ℝ) + 1) ^ 4 := by
        exact_mod_cast qSz_sq_le hl hj.le
      calc (E l (j + 1) : ℝ) * (40 * (qSz l j : ℝ) ^ 2)
          ≤ (E l (Depth.kk l + 1) : ℝ) * (40 * (4 * ((l : ℝ) + 1) ^ 4)) :=
            mul_le_mul hE_le1 (by linarith) (by positivity) (Nat.cast_nonneg _)
        _ = 160 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by ring
    have hw_term :
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
          ((132 + 36 * (SB.C_anc : ℝ)) * (wDepth SB.bank hl j : ℝ)) ≤
        cB * B l j := by
      have hw := wDepth_term_le_B SB hl hj
      have hcoeff : (0 : ℝ) ≤ 132 + 36 * (SB.C_anc : ℝ) := by positivity
      calc (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
              ((132 + 36 * (SB.C_anc : ℝ)) * (wDepth SB.bank hl j : ℝ))
          = (132 + 36 * (SB.C_anc : ℝ)) *
              ((E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
                (wDepth SB.bank hl j : ℝ)) := by ring
        _ ≤ (132 + 36 * (SB.C_anc : ℝ)) * (3 * Real.sqrt SB.C_A * B l j) :=
            mul_le_mul_of_nonneg_left hw hcoeff
        _ = cB * B l j := by dsimp only [cB]; ring
    have hrb_term :
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
          (6 * (SB.C_anc : ℝ) * ((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ)) ≤
        cR * routingTerm l j := by
      have hrb := Rb_mul_Mgrp_le_routingTerm SB hl hj
      have hcoeff : (0 : ℝ) ≤ 6 * (SB.C_anc : ℝ) := by positivity
      calc (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
              (6 * (SB.C_anc : ℝ) * ((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ))
          = (6 * (SB.C_anc : ℝ)) *
              ((E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
                (((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ))) := by ring
        _ ≤ (6 * (SB.C_anc : ℝ)) * (SB.C_rb * routingTerm l j) :=
            mul_le_mul_of_nonneg_left hrb hcoeff
        _ = cR * routingTerm l j := by dsimp only [cR]; ring
    have hpoly_s :
        (E l j : ℝ) * ((2 : ℝ) ^ Depth.ff (Depth.uu l j) *
          (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546)) ≤
        5202 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by
      have hnat : 272 * Round.hcL l H + 24 * Round.jcL l H +
          48 * Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) + 1546 ≤
          5202 * (l + 1) := by
        have hhj := hcL_add_jcL_le_l hl hHle
        have hwn := card_WN_le hl hHle
        omega
      have hR : 272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546 ≤
          5202 * ((l : ℝ) + 1) ^ 4 := by
        have h1 : (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546) ≤
            5202 * ((l : ℝ) + 1) := by exact_mod_cast hnat
        linarith
      calc (E l j : ℝ) * ((2 : ℝ) ^ Depth.ff (Depth.uu l j) *
              (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
                48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
                  (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546))
          = ((E l j : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
              (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
                48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
                  (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546) := by
            ring
        _ ≤ (E l (Depth.kk l + 1) : ℝ) * (5202 * ((l : ℝ) + 1) ^ 4) :=
            mul_le_mul hEs_le hR (by positivity) (Nat.cast_nonneg _)
        _ = 5202 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by ring
    have hseed_term :
        (E l j : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88) ≤
        (2 * (CSF.C_seed : ℝ) + 88) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by
      have h1 : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 4 := one_le_pow₀ hl1
      calc (E l j : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88)
          ≤ (E l (Depth.kk l + 1) : ℝ) *
              ((2 * (CSF.C_seed : ℝ) + 88) * ((l : ℝ) + 1) ^ 4) :=
            mul_le_mul hE_le0 (by linarith only [h1]) (by positivity) (Nat.cast_nonneg _)
        _ = (2 * (CSF.C_seed : ℝ) + 88) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4) := by
            ring
    have hexpand : (E l j : ℝ) * (depthAddG CSF SB hl j : ℝ) =
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (4 * (Mgrp l j : ℝ)) +
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) * (40 * (qSz l j : ℝ) ^ 2) +
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
          ((132 + 36 * (SB.C_anc : ℝ)) * (wDepth SB.bank hl j : ℝ)) +
        (E l j : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l j)) *
          (6 * (SB.C_anc : ℝ) * ((SB.bank hl j hj).Rb : ℝ) * (Mgrp l j : ℝ)) +
        (E l j : ℝ) * ((2 : ℝ) ^ Depth.ff (Depth.uu l j) *
          (272 * (Round.hcL l H : ℝ) + 24 * (Round.jcL l H : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l H) (Round.jcL l H)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) H)) : ℝ) + 1546)) +
        (E l j : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88) := by
      rw [depthAddG, dif_pos hj]
      dsimp only [H]
      push_cast
      ring
    rw [hexpand]
    linarith
  -- Sum over `j ∈ range (kk l)`.
  have hsum_int :
      ∑ j ∈ Finset.range (Depth.kk l), (E l j : ℝ) * (depthAddG CSF SB hl j : ℝ) ≤
        cB * (∑ j ∈ Finset.range (Depth.kk l), B l j) +
        4 * (∑ j ∈ Finset.range (Depth.kk l),
          (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) +
        cR * (∑ j ∈ Finset.range (Depth.kk l), routingTerm l j) +
        (5450 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
    have hs1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hs1
    have hkkR : (Depth.kk l : ℝ) ≤ (l : ℝ) + 1 := by
      have := kk_le_l l; exact_mod_cast (by omega : Depth.kk l ≤ l + 1)
    have hpoly_sum :
        (Depth.kk l : ℝ) * ((5450 + 2 * (CSF.C_seed : ℝ)) *
          ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4)) ≤
        (5450 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
      calc (Depth.kk l : ℝ) * ((5450 + 2 * (CSF.C_seed : ℝ)) *
              ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4))
          ≤ ((l : ℝ) + 1) * ((5450 + 2 * (CSF.C_seed : ℝ)) *
              ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 4)) := by gcongr
        _ = (5450 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 5) := by
            ring
        _ ≤ (5450 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
            gcongr
    linarith
  -- Bound the leaf term `E l (kk l) * (leafLevelCost CSF hl).G_loc`.
  have hleaf :
      (E l (Depth.kk l) : ℝ) * ((leafLevelCost CSF hl).G_loc : ℝ) ≤
        cB * B l (Depth.kk l) +
        (5500150 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
    have hEk_le : (E l (Depth.kk l) : ℝ) ≤ (E l (Depth.kk l + 1) : ℝ) :=
      Nat.cast_le.2 (E_mono l (Nat.le_succ _))
    have hEks_le : (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) ≤
        (E l (Depth.kk l + 1) : ℝ) := by
      have h1 : (E l (Depth.kk l) : ℝ) * (3 * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l))) =
          (E l (Depth.kk l + 1) : ℝ) := by rw [E_succ]; push_cast; rfl
      have hnn : (0 : ℝ) ≤ (E l (Depth.kk l) : ℝ) *
          (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) := by positivity
      linarith only [h1, hnn]
    have hwL :
        (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
          (360 * (wLeaf hl : ℝ)) ≤ cB * B l (Depth.kk l) := by
      have h1 := wLeaf_term_le_B SB hl
      have h360 : 360 * Real.sqrt SB.C_A ≤ cB := by
        have hca : (0 : ℝ) ≤ Real.sqrt SB.C_A := Real.sqrt_nonneg _
        have hprod : (0 : ℝ) ≤ 108 * (SB.C_anc : ℝ) * Real.sqrt SB.C_A := by positivity
        dsimp only [cB]
        linarith only [hca, hprod]
      calc (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
              (360 * (wLeaf hl : ℝ))
          = 360 * ((E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
              (wLeaf hl : ℝ)) := by ring
        _ ≤ 360 * (Real.sqrt SB.C_A * B l (Depth.kk l)) := by linarith only [h1]
        _ = (360 * Real.sqrt SB.C_A) * B l (Depth.kk l) := by ring
        _ ≤ cB * B l (Depth.kk l) := mul_le_mul_of_nonneg_right h360 (B_pos l _).le
    have hpoly_L :
        (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
          (9 * (leafInterpG l : ℝ) + 272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1537) ≤
        5500000 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
      have hnat : 9 * leafInterpG l + 272 * Round.hcL l 0 + 24 * Round.jcL l 0 +
          48 * Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) + 1537 ≤
          5500000 * (l + 1) ^ 11 := by
        have hli := leafInterpG_le hl
        have hhj := hcL_add_jcL_le_l hl (Nat.zero_le _)
        have hwn := card_WN_le hl (Nat.zero_le _)
        have h1 : l + 1 ≤ (l + 1) ^ 11 := by
          calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
            _ ≤ (l + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      have hR : 9 * (leafInterpG l : ℝ) + 272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
          48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
            (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1537 ≤
          5500000 * ((l : ℝ) + 1) ^ 15 := by
        have h1 : (9 * (leafInterpG l : ℝ) + 272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1537) ≤
            5500000 * ((l : ℝ) + 1) ^ 11 := by exact_mod_cast hnat
        linarith only [h1, hpow11_15]
      calc (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
              (9 * (leafInterpG l : ℝ) + 272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
                48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
                  (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1537)
          ≤ (E l (Depth.kk l + 1) : ℝ) * (5500000 * ((l : ℝ) + 1) ^ 15) :=
            mul_le_mul hEks_le hR (by positivity) (Nat.cast_nonneg _)
        _ = 5500000 * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by ring
    have hseed_L :
        (E l (Depth.kk l) : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88) ≤
        (150 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
      have h1 : (1 : ℝ) ≤ ((l : ℝ) + 1) ^ 15 := one_le_pow₀ hl1
      have h2 : 2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 ≤
          2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 15 := by gcongr
      calc (E l (Depth.kk l) : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88)
          ≤ (E l (Depth.kk l + 1) : ℝ) *
              ((150 + 2 * (CSF.C_seed : ℝ)) * ((l : ℝ) + 1) ^ 15) :=
            mul_le_mul hEk_le (by linarith only [h1, h2]) (by positivity) (Nat.cast_nonneg _)
        _ = (150 + 2 * (CSF.C_seed : ℝ)) * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
            ring
    have hexpand : (E l (Depth.kk l) : ℝ) * ((leafLevelCost CSF hl).G_loc : ℝ) =
        (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
          (360 * (wLeaf hl : ℝ)) +
        (E l (Depth.kk l) : ℝ) * (2 : ℝ) ^ Depth.ff (Depth.uu l (Depth.kk l)) *
          (9 * (leafInterpG l : ℝ) + 272 * (Round.hcL l 0 : ℝ) + 24 * (Round.jcL l 0 : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l 0) (Round.jcL l 0)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) 0)) : ℝ) + 1537) +
        (E l (Depth.kk l) : ℝ) * (2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88) := by
      dsimp only [leafLevelCost]
      have hhc0 : Round.hcL l 0 = Depth.ff (Depth.uu l (Depth.kk l)) := rfl
      rw [← hhc0]
      push_cast
      ring
    rw [hexpand]
    linarith only [hwL, hpoly_L, hseed_L]
  -- Combine leaf + internal sums and discharge via `WorkBounds`.
  have hBmerge : cB * B l (Depth.kk l) + cB * (∑ j ∈ Finset.range (Depth.kk l), B l j) =
      cB * (∑ j ∈ Finset.range (Depth.kk l + 1), B l j) := by
    rw [Finset.sum_range_succ]; ring
  have h1 := mul_le_mul_of_nonneg_left (hBsum l hl) hcB_nn
  have h2 := mul_le_mul_of_nonneg_left (hMsum l hl) (by norm_num : (0 : ℝ) ≤ 4)
  have h3 := mul_le_mul_of_nonneg_left
    (show ∑ j ∈ Finset.range (Depth.kk l), routingTerm l j ≤ C_M2 * (2 : ℝ) ^ l from hRsum l hl)
    hcR_nn
  have h4 := mul_le_mul_of_nonneg_left (hEsum l hl) hcP_nn
  have hcomb :
      cB * (∑ j ∈ Finset.range (Depth.kk l + 1), B l j) +
      4 * (∑ j ∈ Finset.range (Depth.kk l),
        (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) +
      cR * (∑ j ∈ Finset.range (Depth.kk l), routingTerm l j) +
      cP * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) ≤ C_G * (2 : ℝ) ^ l := by
    dsimp only [C_G]
    linarith only [h1, h2, h3, h4]
  have hsum_all :
      ((elemLevel_root CSF SB hl).cost.G_loc : ℝ) ≤
        cB * (∑ j ∈ Finset.range (Depth.kk l + 1), B l j) +
        4 * (∑ j ∈ Finset.range (Depth.kk l),
          (E l (j + 1) : ℝ) * (2 : ℝ) ^ (2 * Depth.uu l j - Depth.ff (Depth.uu l j))) +
        cR * (∑ j ∈ Finset.range (Depth.kk l), routingTerm l j) +
        cP * ((E l (Depth.kk l + 1) : ℝ) * ((l : ℝ) + 1) ^ 15) := by
    dsimp only [cP]
    linarith only [hEq, hsum_int, hleaf, hBmerge]
  exact hsum_all.trans hcomb

end HeightInduction

/-! ### Part 7: Parametric selection theorem `select_of_coherentSeedFam` -/

/-- **Parametric root coherent selection theorem (Proposition 3.1 selection engine)**:
for ANY `CSF : CoherentSeedFam`, ANY `SB : ScheduleBanks`, and ANY `AbsSupply` proof for
`CSF.fam`, constructs a universal constant `Csel : ℝ` satisfying
`Round.SelectWith (Round.finCore CSF.fam hS) Csel`. -/
theorem select_of_coherentSeedFam (CSF : CoherentSeedFam) (SB : ScheduleBanks)
    (hS : ∀ l (hl : 4095 ≤ l), Round.AbsSupply (CSF.fam l) hl) :
    ∃ Csel : ℝ, Round.SelectWith (Round.finCore CSF.fam hS) Csel := by
  obtain ⟨C_G, hCG, hG⟩ := elemLevel_root_G_loc_le CSF SB
  refine rootSelectOfLevel CSF SB hS (fun hl => elemLevel_root CSF SB hl)
    (C_lin := C_G) (C_ind := 16) (C_prod := 2 * C_G)
    hCG (by norm_num) (by linarith)
    (fun hl => (Nat.cast_le.2 (elemLevel_upto_cost_dom CSF SB hl (Depth.kk _ + 1) (by omega) le_rfl).1).trans (hG hl))
    (fun hl => hG hl)
    (fun hl => (Nat.cast_le.2 (elemLevel_upto_cost_dom CSF SB hl (Depth.kk _ + 1) (by omega) le_rfl).2.1).trans (hG hl))
    (fun hl => (Nat.cast_le.2 (elemLevel_upto_cost_dom CSF SB hl (Depth.kk _ + 1) (by omega) le_rfl).2.2).trans (hG hl))
    (fun hl => elemLevel_root_indOps_le CSF SB hl)
    (fun hl => ?_)
  have hRT : ((elemLevel_root CSF SB hl).cost.readTot : ℝ) ≤ C_G * (2 : ℝ) ^ _ :=
    (Nat.cast_le.2 (elemLevel_upto_cost_dom CSF SB hl (Depth.kk _ + 1) (by omega) le_rfl).2.2).trans (hG hl)
  calc ((elemLevel_root CSF SB hl).cost.readProd : ℝ)
      ≤ 2 * ((_ : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL _) *
          ((elemLevel_root CSF SB hl).cost.readTot : ℝ) :=
        elemLevel_root_readProd_le CSF SB hl
    _ ≤ 2 * ((_ : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL _) * (C_G * (2 : ℝ) ^ _) :=
        mul_le_mul_of_nonneg_left hRT (by positivity)
    _ = (2 * C_G) * ((_ : ℝ) + 1) ^ 4 * (2 : ℝ) ^ (2 * Depth.LL _) * (2 : ℝ) ^ _ := by ring

end Prop21

end Graded
