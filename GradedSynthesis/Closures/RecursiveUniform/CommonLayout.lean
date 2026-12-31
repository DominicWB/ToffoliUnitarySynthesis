import GradedSynthesis.Level.RtFinX
import GradedSynthesis.Level.ERead
import GradedSynthesis.Endpoint.Results

/-!
# Proposition 3.1 with explicit common circuit layout parameterized by classical data

For at least 4095 data wires, this module gives the common layout of Proposition 3.1(i)–(ii).
Under the hypotheses of `Graded.CommonLayout.progCirc_spec` and `Graded.CommonLayout.selBinCirc_spec`, the programs share a
persistent work register `Fin (work |D|)`, an isometry `J₀` and a **common
circuit layout parameterized solely by classical program data**:

* Classical program data: `Desc D = Round.FDesc (Round.walshFam |D|) (Depth.kk |D| + 1)`
  (trees of Walsh basis seeds and rounded leaf matrices).
* **Single-program common layout (`progCirc`)**: a fixed temporary-qubit count `progTemp |D|`
  and fixed measurement-record weight vector `layoutWeights |D|` (both depending **only on
  `|D|`**, independent of the program `ω`), such that for every `ω : Desc D`, `progCirc D hl ω`
  is an elementary circuit on the fixed wire type `(D ⊕ Fin (concWork |D|)) ⊕ Fin (progTemp |D|)`
  satisfying `RecordsAre (progCirc D hl ω) (cleanEmb _ _) (cleanEmb _ _) (unit ω) (layoutWeights |D|)`
  with `O(d)` Toffoli gates and width and `O(d² / log₂(2 + d))` total operations.
* **Coherent binary selection common layout (`selBinCirc`)**: for every control width `c` and
  list length `m ≥ 1`, a fixed temporary-qubit count `selTemp |D| c m` and the same fixed
  measurement-record weight vector `layoutWeights |D|` (both depending **only on `(|D|, c, m)`**,
  independent of `xs : Fin m → Desc D` and the mode table `op`), such that `selBinCirc` is an
  elementary circuit on
  `((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork |D|)))) ⊕ Fin (selTemp |D| c m))`
  satisfying `RecordsAre ... (selBinOp (unit ∘ xs) op) (layoutWeights |D|)` with exact identity
  action on padded indices `j ≥ m` and unused control settings, and `T_of, W = O_c(d √m)`,
  `G = O_c(d² m / log₂(2 + d m))`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace CommonLayout

open Level Level.Pub Level.RtSel Round Depth

/-! ### Three-way operation mode and general binary coherent selection `SEL_bin` -/

/-- Three-way operation choice on a program unitary `W`: forward `W`, adjoint `Wᴴ`, or
identity `1`. -/
inductive Mode3 : Type where
  | fwd : Mode3
  | adj : Mode3
  | id : Mode3
  deriving DecidableEq, Repr

namespace Mode3

/-- Logical operator selected by a `Mode3` value. -/
noncomputable def apply {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) : Mode3 → Op R
  | .fwd => W
  | .adj => Wᴴ
  | .id => 1

/-- Two-bit encoding matching `Graded.modeOp`:
`fwd ↦ (true, false)`, `adj ↦ (false, true)`, `id ↦ (false, false)`. -/
def toBits : Mode3 → Bits (Fin 2)
  | .fwd => fun i => decide (i = 0)
  | .adj => fun i => decide (i = 1)
  | .id => fun _ => false

lemma modeOp_toBits {R : Type*} [Fintype R] [DecidableEq R] (W : Op R) (m : Mode3) :
    modeOp W (m.toBits) = m.apply W := by
  cases m <;> simp [modeOp, toBits, apply]

end Mode3

/-- Integer value `0 ≤ bitsVal y < 2^L` of a bit vector `y : Bits (Fin L)`. -/
def bitsVal {L : ℕ} (y : Bits (Fin L)) : ℕ := (Rk.rk y : ℕ)

/-- Padded `2^{⌈log₂ m⌉}`-entry array repeating entry `0` for padded indices `j ≥ m`. -/
def padList {α : Type*} {m : ℕ} (hm : 0 < m) (xs : Fin m → α) :
    Bits (Fin (Nat.clog 2 m)) → α :=
  fun y => if h : bitsVal y < m then xs ⟨bitsVal y, h⟩ else xs ⟨0, hm⟩

/-- Two-bit mode encoding for `(op, a, y)`: `Mode3.id` whenever `bitsVal y ≥ m`. -/
def modeBitsOf {c m : ℕ} (op : Fin m → Bits (Fin c) → Mode3)
    (a : Bits (Fin c)) (y : Bits (Fin (Nat.clog 2 m))) : Bits (Fin 2) :=
  if h : bitsVal y < m then (op ⟨bitsVal y, h⟩ a).toBits else Mode3.id.toBits

/-- Action of `selBinOp` on a single `(a, y)` sector. -/
noncomputable def selEntry {c m : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Fin m → Op R) (op : Fin m → Bits (Fin c) → Mode3)
    (a : Bits (Fin c)) (y : Bits (Fin (Nat.clog 2 m))) : Op R :=
  if h : bitsVal y < m then (op ⟨bitsVal y, h⟩ a).apply (W ⟨bitsVal y, h⟩) else 1

/-- General binary coherent selection operator `SEL_bin` for `m` unitaries `W : Fin m → Op R`,
constant control register `Fin c`, and per-`(j, a)` operation table `op`, acting as the exact
identity `1` on padded indices `bitsVal y ≥ m` and whenever `op j a = .id`. -/
noncomputable def selBinOp {c m : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Fin m → Op R) (op : Fin m → Bits (Fin c) → Mode3) :
    Op (Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ R)) :=
  selectOp (L := c) fun a => selectOp (L := Nat.clog 2 m) fun y => selEntry W op a y

lemma modeOp_padList_modeBitsOf {c m : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (hm : 0 < m) (W : Fin m → Op R) (op : Fin m → Bits (Fin c) → Mode3)
    (a : Bits (Fin c)) (y : Bits (Fin (Nat.clog 2 m))) :
    modeOp (padList hm W y) (modeBitsOf op a y) = selEntry W op a y := by
  unfold padList modeBitsOf selEntry
  by_cases h : bitsVal y < m
  · rw [dif_pos h, dif_pos h, dif_pos h, Mode3.modeOp_toBits]
  · rw [dif_neg h, dif_neg h, dif_neg h, Mode3.modeOp_toBits]; rfl

lemma selBinOp_eq_blk {c m : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (W : Fin m → Op R) (op : Fin m → Bits (Fin c) → Mode3) :
    selBinOp W op = Colour.blk (Sum.inr ∘ Sum.inr : R → Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ R))
      (fun z => selEntry W op (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl)) := by
  unfold selBinOp
  ext z z'
  simp only [selectOp, Colour.blk, Matrix.of_apply]
  by_cases ha : z ∘ Sum.inl = z' ∘ Sum.inl
  · rw [if_pos ha]
    by_cases hy : (z ∘ Sum.inr) ∘ Sum.inl = (z' ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos hy]
      have hag : AgreeOff (Sum.inr ∘ Sum.inr : R → Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ R)) z z' := by
        intro v hv
        rcases v with i | (j | r)
        · exact congrFun ha i
        · exact congrFun hy j
        · exact absurd ⟨r, rfl⟩ hv
      rw [if_pos hag, ha, hy]
      rfl
    · rw [if_neg hy]
      have hnag : ¬ AgreeOff (Sum.inr ∘ Sum.inr : R → Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ R)) z z' := by
        intro hag; apply hy; funext j
        exact hag (.inr (.inl j)) (by rintro ⟨r, hr⟩; cases hr)
      rw [if_neg hnag]
  · rw [if_neg ha]
    have hnag : ¬ AgreeOff (Sum.inr ∘ Sum.inr : R → Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ R)) z z' := by
      intro hag; apply ha; funext i
      exact hag (.inl i) (by rintro ⟨r, hr⟩; cases hr)
    rw [if_neg hnag]

/-! ### Exact `RecordsAre` preservation along wire maps and for `selS` -/

/-- Exact fixed measurement-record weights at data dimension `2^l`: strictly independent of
the program description `ω`, list length `m`, control width `c`, and mode table `op`. -/
noncomputable def layoutWeights (l : ℕ) : List ℝ :=
  teleWeights ((plan l).A (kk l + 1))

lemma layoutWeights_valid (l : ℕ) : Weights (layoutWeights l) 1 :=
  teleWeights_weights _

lemma records_map_wireCompat {ι κ K₁ K₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    {f : ι → κ} {i₁ : K₁ → ι} {i₂ : K₂ → κ} {h : K₁ → K₂}
    (hw : WireCompat f i₁ i₂ h) {c : Circ ι} {V : Op K₁} {γ : List ℝ}
    (hc : RecordsAre c (bemb (zeroExt i₁)) (bemb (zeroExt i₁)) V γ) :
    RecordsAre (c.map f) (bemb (zeroExt i₂)) (bemb (zeroExt i₂)) (liftOp h V) γ := by
  unfold RecordsAre at hc ⊢
  rw [Circ.recs_map hw.inj_f, List.forall₂_map_left_iff]
  refine hc.imp fun R g hRg => ?_
  have hR : R * bemb (zeroExt i₁) = bemb (zeroExt i₁) * ((g : ℂ) • V) := by
    rw [hRg, Matrix.mul_smul]
  rw [liftOp_mul_bemb_of_compat hw hR, liftOp_smul hw.inj_h, Matrix.mul_smul]

/-- This result holds under the hypotheses of `Graded.CommonLayout.selS_records`. Exact `RecordsAre` strengthening of `RtSel.selS_spec`: the explicit selection circuit `selS`
has fixed record weights `layoutWeights |D|` independent of `L` and `xs`. -/
theorem selS_records (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
    (σ : DWL (Fintype.card D) ≃ D) (ω : WWL (Fintype.card D) ≃ Fin (concWork (Fintype.card D)))
    (L : ℕ) (xs : Bits (Fin L) → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (eT : TWRt (Fintype.card D) L ≃ Fin (Fintype.card (TWRt (Fintype.card D) L))) :
    RecordsAre (selS D hl σ ω L xs eT)
      (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))))
        (Fin (Fintype.card (TWRt (Fintype.card D) L))))
      (cleanEmb (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D)))))
        (Fin (Fintype.card (TWRt (Fintype.card D) L))))
      (modeSelect fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1) (xs y)))
      (layoutWeights (Fintype.card D)) := by
  have hrc := (circX (plan (Fintype.card D)) hl (top_plan hl) (kk (Fintype.card D) + 1) le_rfl
    (L - L / 2) (L / 2) 0
    (rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
      (labRt L xs))).2
  have h1 := records_rootCirc (plan (Fintype.card D)) (F := walshFam (Fintype.card D)) hl
    (kk (Fintype.card D) + 1) (L - L / 2) (L / 2) (ScRt (Fintype.card D) L) rfl (labRt L xs)
    (rootCall hl L xs) hrc.2
  have h2 : RecordsAre (Circ.legal (rootCirc (plan (Fintype.card D)) hl (kk (Fintype.card D) + 1)
      (L - L / 2) (L / 2) (ScRt (Fintype.card D) L)
      (rootDesc (plan (Fintype.card D)) (kk (Fintype.card D) + 1) (L - L / 2) (L / 2)
        (labRt L xs)) (rootCall hl L xs)))
      (cleanEmb _ _) (cleanEmb _ _)
      (modeSelect fun y => decU hl (kk (Fintype.card D) + 1) (labRt L xs y))
      (layoutWeights (Fintype.card D)) := by
    unfold RecordsAre at h1 ⊢
    rwa [Circ.recs_legal]
  have hw1 : WireCompat
      (Sum.map id (eT : TWRt (Fintype.card D) L ≃ Fin (Fintype.card (TWRt (Fintype.card D) L))))
      (Sum.inl : PW (Fintype.card D) (kk (Fintype.card D) + 1) (L - L / 2 + L / 2) → _)
      (Sum.inl : PW (Fintype.card D) (kk (Fintype.card D) + 1) (L - L / 2 + L / 2) → _) id :=
    { inj_f := Sum.map_injective.2 ⟨Function.injective_id, eT.injective⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := Function.injective_id
      comm := fun _ => rfl
      temp := by
        rintro (p | t) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  rw [cleanEmb_eq] at h2
  have h3 := records_map_wireCompat hw1 h2
  rw [liftOp_id] at h3
  have hw2 : WireCompat
      (Sum.map (ePWS D σ ω L) (id : Fin (Fintype.card (TWRt (Fintype.card D) L)) → _))
      (Sum.inl : PW (Fintype.card D) (kk (Fintype.card D) + 1) (L - L / 2 + L / 2) → _)
      (Sum.inl : (Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) → _)
      (ePWS D σ ω L) :=
    { inj_f := Sum.map_injective.2 ⟨(ePWS D σ ω L).injective, Function.injective_id⟩
      inj_i₁ := Sum.inl_injective
      inj_i₂ := Sum.inl_injective
      inj_h := (ePWS D σ ω L).injective
      comm := fun _ => rfl
      temp := by
        rintro (p | t) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases hq }
  have h4 := records_map_wireCompat hw2 h3
  rw [← cleanEmb_eq] at h4
  rw [ePWS, liftOp_modeSelect] at h4
  have hfam : (fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1) (xs y))) =
      fun y => liftOp (eIfaceS D σ ω) (decU hl (kk (Fintype.card D) + 1)
        (labRt L xs (y ∘ finCongr (splitL L)))) := by
    funext y; rw [labRt_comp]
  rw [hfam]
  exact h4

/-! ### Single-program common circuit layout parameterized by classical data `ω` -/

/-- Temporary wire type of the single-program common circuit layout before renumbering temporaries:
persistent wires `R = D ⊕ Fin (concWork |D|)` and temporary wires `Fin 2 ⊕ Fin t₀`. -/
abbrev SingleTW (q : ℕ) : Type := Fin 2 ⊕ Fin (Fintype.card (TWRt q 0))

/-- Fixed temporary-qubit count of a single program at data dimension `2^q` (independent of
the program description `ω`). -/
noncomputable def progTemp (q : ℕ) : ℕ := Fintype.card (SingleTW q)

/-- Wire equivalence putting `Fin 2 ⊕ Fin 0` into the temporary register of a single program. -/
def singlePlace (R : Type) (t₀ : ℕ) :
    ((Fin 2 ⊕ (Fin 0 ⊕ R)) ⊕ Fin t₀) ≃ (R ⊕ (Fin 2 ⊕ Fin t₀)) where
  toFun
    | .inl (.inl b) => .inr (.inl b)
    | .inl (.inr (.inl i)) => Fin.elim0 i
    | .inl (.inr (.inr r)) => .inl r
    | .inr k => .inr (.inr k)
  invFun
    | .inl r => .inl (.inr (.inr r))
    | .inr (.inl b) => .inl (.inl b)
    | .inr (.inr k) => .inr k
  left_inv x := by
    rcases x with (b | (i | r)) | k
    · rfl
    · exact Fin.elim0 i
    · rfl
    · rfl
  right_inv x := by rcases x with r | (b | k) <;> rfl

/-- Raw single-program circuit: flip mode wire `0` to `true` (`fwd` mode), run `selS` at
`L = 0` on `fun _ => x`, then unflip mode wire `0` back to `false`. -/
noncomputable def progCircRaw (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D)
    (x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    Circ ((D ⊕ Fin (concWork (Fintype.card D))) ⊕ SingleTW (Fintype.card D)) :=
  let cs := selS D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  let x0 : Gate ((D ⊕ Fin (concWork (Fintype.card D))) ⊕ SingleTW (Fintype.card D)) :=
    Gate.x (.inr (.inl 0))
  (Circ.ofList [x0]).seq
    ((cs.map (singlePlace (D ⊕ Fin (concWork (Fintype.card D))) _)).seq (Circ.ofList [x0]))

/-- **Single-program common circuit** on the fixed wire type
`(D ⊕ Fin (concWork |D|)) ⊕ Fin (progTemp |D|)`, parameterized solely by classical program
data `x : FDesc (walshFam |D|) (kk |D| + 1)`. -/
noncomputable def progCirc (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D)
    (x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    Circ ((D ⊕ Fin (concWork (Fintype.card D))) ⊕ Fin (progTemp (Fintype.card D))) :=
  (progCircRaw D hl x).map (Sum.map id (Fintype.equivFin (SingleTW (Fintype.card D))))

/-- Program unitary on `D ⊕ Fin (concWork |D|)` for `finCoreX`. -/
noncomputable def progUnitX {D : Type} [Fintype D] [DecidableEq D]
    (x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    Op (D ⊕ Fin (concWork (Fintype.card D))) :=
  (finCoreX walshFam absSupply_walshFam).unit x

private lemma x_listOp_mul_self {W : Type} [Fintype W] [DecidableEq W] (w : W) :
    Circ.listOp [Gate.x w] * Circ.listOp [Gate.x w] = 1 := by
  simp only [Circ.listOp, Matrix.one_mul]
  have h := Gate.op_conjTranspose_mul_self (Gate.x w)
  have hH : (Gate.x w).opᴴ = (Gate.x w).op := by
    rw [Node.op_x']
    exact Node.mono_invol_conjTranspose (Node.xFun_xFun w)
  rwa [hH] at h

private lemma records_progCircRaw (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D)
    (x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1)) :
    RecordsAre (progCircRaw D hl x)
      (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (SingleTW (Fintype.card D)))
      (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (SingleTW (Fintype.card D)))
      (progUnitX x) (layoutWeights (Fintype.card D)) := by
  let R := D ⊕ Fin (concWork (Fintype.card D))
  let t₀ := Fintype.card (TWRt (Fintype.card D) 0)
  let cs := selS D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  let U : Op R := progUnitX x
  have hU : liftOp (eIfaceS D (eDataX D hl) (ωX hl)) (decU hl (kk (Fintype.card D) + 1) x) = U :=
    (finCoreX_unit walshFam absSupply_walshFam D hl x).symm
  have hcs := selS_records D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  simp only [hU] at hcs
  let e : ((Fin 2 ⊕ (Fin 0 ⊕ R)) ⊕ Fin t₀) ≃ (R ⊕ SingleTW (Fintype.card D)) := singlePlace R t₀
  let eP : (Fin 2 ⊕ (Fin 0 ⊕ R)) ≃ (R ⊕ Fin 2) :=
    { toFun := fun
        | .inl b => .inr b
        | .inr (.inl i) => Fin.elim0 i
        | .inr (.inr r) => .inl r
      invFun := fun
        | .inl r => .inr (.inr r)
        | .inr b => .inl b
      left_inv := fun a => by
        rcases a with b | (i | r)
        · rfl
        · exact Fin.elim0 i
        · rfl
      right_inv := fun a => by rcases a with r | b <;> rfl }
  let embM : (R ⊕ Fin 2) → (R ⊕ SingleTW (Fintype.card D)) := fun
    | .inl r => .inl r
    | .inr b => .inr (.inl b)
  have hw : WireCompat e Sum.inl embM eP :=
    { inj_f := e.injective
      inj_i₁ := Sum.inl_injective
      inj_i₂ := by rintro (r | b) (r' | b') h <;> simp [embM] at h <;> subst h <;> rfl
      inj_h := eP.injective
      comm := fun a => by
        rcases a with b | (i | r)
        · rfl
        · exact Fin.elim0 i
        · rfl
      temp := by
        rintro (p | k) ha
        · exact absurd ⟨p, rfl⟩ ha
        · rintro ⟨q, hq⟩; cases q <;> simp [e, singlePlace, embM] at hq }
  rw [cleanEmb_eq] at hcs
  have hmap := records_map_wireCompat hw hcs
  let x0 : Gate (R ⊕ SingleTW (Fintype.card D)) := Gate.x (.inr (.inl 0))
  let fM : Bits R → Bits (R ⊕ Fin 2) := fun r => Sum.elim r (fun b : Fin 2 => decide (b = 0))
  have hPrep : Circ.listOp [x0] * cleanEmb R (SingleTW (Fintype.card D)) =
      bemb (zeroExt embM) * bemb fM := by
    rw [cleanEmb_eq, bemb_mul_bemb]
    have hcl : ∀ g ∈ ([x0] : List (Gate (R ⊕ SingleTW (Fintype.card D)))), Circ.Classical g := by
      intro g hg; rw [List.mem_singleton] at hg; subst hg; trivial
    rw [Circ.listOp_classical _ hcl, bemb, bemb, mono_mul_mono]
    congr 1
    · have hEmbInj : Function.Injective embM := hw.inj_i₂
      funext k w
      simp only [Function.comp_apply, id_eq, Circ.listFn, Gate.fn, x0, xFun, Function.update_apply]
      rcases w with r | (b | kt)
      · have hne : (Sum.inl r : R ⊕ SingleTW (Fintype.card D)) ≠ .inr (.inl 0) := by simp
        rw [if_neg hne, zeroExt_apply_image Sum.inl_injective]
        exact (zeroExt_apply_image hEmbInj (fM k) (.inl r)).symm
      · change (if (Sum.inr (.inl b) : R ⊕ SingleTW (Fintype.card D)) = .inr (.inl 0) then _ else _) =
          zeroExt embM (fM k) (embM (.inr b))
        rw [show zeroExt embM (fM k) (embM (.inr b)) = fM k (.inr b) from
          zeroExt_apply_image hEmbInj (fM k) (.inr b)]
        have hz0 : zeroExt (Sum.inl : R → R ⊕ SingleTW (Fintype.card D)) k (.inr (.inl 0)) = false :=
          zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
        have hz1 : zeroExt (Sum.inl : R → R ⊕ SingleTW (Fintype.card D)) k (.inr (.inl 1)) = false :=
          zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
        fin_cases b <;> simp [fM, hz0, hz1]
      · have hne : (Sum.inr (.inr kt) : R ⊕ SingleTW (Fintype.card D)) ≠ .inr (.inl 0) := by simp
        rw [if_neg hne]
        have hz1 : zeroExt (Sum.inl : R → R ⊕ SingleTW (Fintype.card D)) k (.inr (.inr kt)) = false :=
          zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
        have hz2 : zeroExt embM (fM k) (.inr (.inr kt)) = false :=
          zeroExt_apply_of_not_mem _ _ (by rintro ⟨q, hq⟩; cases q <;> simp [embM] at hq)
        rw [hz1, hz2]
    · funext k; simp
  have hInter : liftOp eP (modeSelect fun (_ : Bits (Fin 0)) => U) * bemb fM = bemb fM * U := by
    ext q r
    rw [mul_bemb_apply, bemb_mul_apply, liftOp_apply eP.injective]
    have hRHS : (∑ r' : Bits R, if q = fM r' then U r' r else 0) =
        if q = fM (q ∘ Sum.inl) then U (q ∘ Sum.inl) r else 0 := by
      rw [Finset.sum_eq_single (q ∘ Sum.inl)]
      · intro r' _ hr'
        rw [if_neg]
        intro hq
        apply hr'
        funext i
        have := congrFun hq (.inl i)
        simpa [fM] using this.symm
      · simp
    rw [hRHS]
    have hag : AgreeOff eP q (fM r) := fun w hw => absurd ⟨eP.symm w, eP.apply_symm_apply w⟩ hw
    rw [if_pos hag]
    simp only [modeSelect]
    rw [selectOp, Matrix.of_apply]
    have hmode : (fM r ∘ eP) ∘ Sum.inl = fun b : Fin 2 => decide (b = 0) := by
      funext b; rfl
    have hmodeEq : (q ∘ eP) ∘ Sum.inl = (fM r ∘ eP) ∘ Sum.inl ↔ q = fM (q ∘ Sum.inl) := by
      constructor
      · intro h
        funext w
        rcases w with i | b
        · rfl
        · have hb := congrFun h b
          simpa [eP, fM] using hb
      · intro h
        funext b
        have hb := congrFun h (.inr b)
        simpa [eP, fM] using hb
    by_cases hq : q = fM (q ∘ Sum.inl)
    · rw [if_pos (hmodeEq.2 hq), if_pos hq]
      have hqmode : (q ∘ eP) ∘ Sum.inl = fun b : Fin 2 => decide (b = 0) :=
        (hmodeEq.2 hq).trans hmode
      rw [hqmode]
      have h01 : ((1 : Fin 2) = 0) = False := by decide
      simp only [modeOp, h01, decide_true, decide_false, and_self, if_true, selectOp, Matrix.of_apply]
      have h0 : ((q ∘ eP) ∘ Sum.inr) ∘ Sum.inl = ((fM r ∘ eP) ∘ Sum.inr) ∘ Sum.inl := by
        funext i; exact Fin.elim0 i
      rw [if_pos h0]
      rfl
    · rw [if_neg (fun h => hq (hmodeEq.1 h)), if_neg hq]
  have hInv : Circ.listOp [x0] * Circ.listOp [x0] = 1 :=
    x_listOp_mul_self (W := R ⊕ SingleTW (Fintype.card D)) (.inr (.inl 0))
  have hRecs : (progCircRaw D hl x).recs =
      (cs.map e).recs.map fun Rr => Circ.listOp [x0] * Rr * Circ.listOp [x0] := by
    simp only [progCircRaw, Circ.recs_seq, Circ.recs_ofList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    induction (cs.map e).recs with
    | nil => rfl
    | cons Rr l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Matrix.mul_assoc] at ih ⊢
      congr 1
  unfold RecordsAre at hmap ⊢
  rw [hRecs, List.forall₂_map_left_iff]
  refine hmap.imp fun Rr g hRg => ?_
  calc Circ.listOp [x0] * Rr * Circ.listOp [x0] * cleanEmb R (SingleTW (Fintype.card D))
      = Circ.listOp [x0] * ((Rr * bemb (zeroExt embM)) * bemb fM) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hPrep, ← Matrix.mul_assoc Rr]
    _ = Circ.listOp [x0] * (((g : ℂ) • (bemb (zeroExt embM) *
          liftOp eP (modeSelect fun _ : Bits (Fin 0) => U))) * bemb fM) := by rw [hRg]
    _ = (g : ℂ) • (Circ.listOp [x0] * (bemb (zeroExt embM) *
          (liftOp eP (modeSelect fun _ : Bits (Fin 0) => U) * bemb fM))) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (bemb (zeroExt embM))]
    _ = (g : ℂ) • (Circ.listOp [x0] * ((bemb (zeroExt embM) * bemb fM) * U)) := by
          rw [hInter, Matrix.mul_assoc]
    _ = (g : ℂ) • ((Circ.listOp [x0] * Circ.listOp [x0]) *
          cleanEmb R (SingleTW (Fintype.card D)) * U) := by
          rw [← hPrep, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = (g : ℂ) • (cleanEmb R (SingleTW (Fintype.card D)) * U) := by
          rw [hInv, Matrix.one_mul]

/-- **Single-program common-layout specification**: for `|D| ≥ 4095` and every `x : FDesc ...`, `progCirc D hl x`
is elementary, lives on the fixed wire set `(D ⊕ Fin (concWork |D|)) ⊕ Fin (progTemp |D|)`,
implements `progUnitX x` with the exact fixed record weights `layoutWeights |D|`, and satisfies
`T_of, W ≤ C_p d` and `G ≤ C_p d² / log₂(2 + d)`. -/
theorem progCirc_spec :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
        (x : FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1)),
        (progCirc D hl x).Elem ∧
        RecordsAre (progCirc D hl x)
          (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (Fin (progTemp (Fintype.card D))))
          (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (Fin (progTemp (Fintype.card D))))
          (progUnitX x) (layoutWeights (Fintype.card D)) ∧
        ((progCirc D hl x).tofCount : ℝ) ≤ Cp * (2 : ℝ) ^ Fintype.card D ∧
        (Fintype.card ((D ⊕ Fin (concWork (Fintype.card D))) ⊕
            Fin (progTemp (Fintype.card D))) : ℝ) ≤ Cp * (2 : ℝ) ^ Fintype.card D ∧
        ((progTemp (Fintype.card D) + (progCirc D hl x).opCount : ℕ) : ℝ) ≤
          Cp * (((2 : ℝ) ^ Fintype.card D) ^ 2 / Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D)) := by
  obtain ⟨Csel, hCsel⟩ := selS_bounds
  refine ⟨max Csel 1 + 4, by positivity, fun D _ _ hl x => ?_⟩
  let cs := selS D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  obtain ⟨hEcs, -, -, -, -⟩ := selS_spec D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  obtain ⟨hT0, hW0, hO0⟩ := hCsel D hl (eDataX D hl) (ωX hl) 0 (fun _ => x) (Fintype.equivFin _)
  have hrawElem : (progCircRaw D hl x).Elem := by
    refine Circ.Elem.seq ?_ (Circ.Elem.seq (hEcs.map (singlePlace _ _).injective) ?_)
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  have hElem : (progCirc D hl x).Elem :=
    hrawElem.map (Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩)
  have hRec : RecordsAre (progCirc D hl x)
      (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (Fin (progTemp (Fintype.card D))))
      (cleanEmb (D ⊕ Fin (concWork (Fintype.card D))) (Fin (progTemp (Fintype.card D))))
      (progUnitX x) (layoutWeights (Fintype.card D)) := by
    have h1 := records_progCircRaw D hl x
    have hw : WireCompat
        (Sum.map id (Fintype.equivFin (SingleTW (Fintype.card D))) :
          (D ⊕ Fin (concWork (Fintype.card D))) ⊕ SingleTW (Fintype.card D) →
          (D ⊕ Fin (concWork (Fintype.card D))) ⊕ Fin (progTemp (Fintype.card D)))
        Sum.inl Sum.inl id :=
      { inj_f := Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩
        inj_i₁ := Sum.inl_injective
        inj_i₂ := Sum.inl_injective
        inj_h := Function.injective_id
        comm := fun _ => rfl
        temp := by
          rintro (p | t) ha
          · exact absurd ⟨p, rfl⟩ ha
          · rintro ⟨q, hq⟩; cases hq }
    rw [cleanEmb_eq] at h1 ⊢
    have h2 := records_map_wireCompat hw h1
    rwa [liftOp_id] at h2
  have hTof : (progCirc D hl x).tofCount = cs.tofCount := by
    simp [progCirc, progCircRaw, Circ.tofCount_map, Circ.tofCount_seq, Circ.tofCount_ofList,
      Gate.tof, cs]
  have hOp : (progCirc D hl x).opCount = cs.opCount + 2 := by
    simp only [progCirc, progCircRaw, Circ.opCount_map, Circ.opCount_seq, Circ.opCount_ofList,
      List.length_cons, List.length_nil, cs]
    ring
  have hCard : Fintype.card ((D ⊕ Fin (concWork (Fintype.card D))) ⊕
        Fin (progTemp (Fintype.card D))) =
      Fintype.card ((Fin 2 ⊕ (Fin 0 ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
        Fin (Fintype.card (TWRt (Fintype.card D) 0))) := by
    simp only [progTemp, SingleTW, Fintype.card_sum, Fintype.card_fin]
    ring
  have hT0' : (cs.tofCount : ℝ) ≤ Csel * (2 : ℝ) ^ Fintype.card D := by
    simpa [pow_zero, Real.sqrt_one, mul_one] using hT0
  have hW0' : (Fintype.card ((Fin 2 ⊕ (Fin 0 ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
      Fin (Fintype.card (TWRt (Fintype.card D) 0))) : ℝ) ≤ Csel * (2 : ℝ) ^ Fintype.card D := by
    simpa [pow_zero, Real.sqrt_one, mul_one] using hW0
  have hO0' : ((Fintype.card (TWRt (Fintype.card D) 0) + cs.opCount : ℕ) : ℝ) ≤
      Csel * (((2 : ℝ) ^ Fintype.card D) ^ 2 / Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D)) := by
    simpa [pow_zero, mul_one] using hO0
  have hd_pos : (1 : ℝ) ≤ (2 : ℝ) ^ Fintype.card D := one_le_pow₀ (by norm_num)
  have hCs_le : Csel ≤ max Csel 1 + 4 := le_trans (le_max_left _ _) (by linarith)
  have hratio : (1 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card D) ^ 2 /
      Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D) := by
    have hlog_pos : 0 < Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D) :=
      Real.logb_pos (by norm_num) (by linarith)
    rw [one_le_div hlog_pos]
    have h1 : Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D) ≤ (Fintype.card D : ℝ) + 2 := by
      have h2 : 2 + (2 : ℝ) ^ Fintype.card D ≤ (2 : ℝ) ^ (Fintype.card D + 2) := by
        rw [pow_add]; norm_num; linarith
      calc Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D)
          ≤ Real.logb 2 ((2 : ℝ) ^ (Fintype.card D + 2)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) h2
        _ = (Fintype.card D : ℝ) + 2 := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; push_cast; ring
    have hnd := Level.n_le_d (Fintype.card D) (by omega)
    have hnd2 : (Fintype.card D : ℝ) + 2 ≤ ((2 : ℝ) ^ Fintype.card D) ^ 2 := by
      have h1d : (2 : ℝ) ^ Fintype.card D ≥ 4 := by
        have : 2 ≤ Fintype.card D := by omega
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ Fintype.card D := by gcongr; norm_num
      nlinarith only [hnd, h1d]
    linarith only [h1, hnd2]
  refine ⟨hElem, hRec, ?_, ?_, ?_⟩
  · rw [hTof]
    exact hT0'.trans (mul_le_mul_of_nonneg_right hCs_le (by positivity))
  · rw [hCard]
    exact hW0'.trans (mul_le_mul_of_nonneg_right hCs_le (by positivity))
  · have hpt : progTemp (Fintype.card D) = 2 + Fintype.card (TWRt (Fintype.card D) 0) := by
      simp [progTemp, SingleTW]
    rw [hOp]
    have hsum : progTemp (Fintype.card D) + (cs.opCount + 2) =
        Fintype.card (TWRt (Fintype.card D) 0) + cs.opCount + 4 := by omega
    rw [hsum]
    push_cast at hO0' ⊢
    have h1 : Csel * (((2 : ℝ) ^ Fintype.card D) ^ 2 / Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D)) ≤
        max Csel 1 * (((2 : ℝ) ^ Fintype.card D) ^ 2 /
          Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hratio])
    linarith only [hO0', h1, hratio]

/-! ### Common circuit layout for general `SEL_bin` parameterized by `(xs, op)` -/

/-- Persistent wires of `SEL_bin`: control register `Fin c`, binary index `Fin L`, and
program wires `R`. -/
abbrev SelPW (c L : ℕ) (R : Type) : Type := Fin c ⊕ (Fin L ⊕ R)

/-- Classical mode-lookup scratch wires (`L_r = L - ⌊L/2⌋`, `L_c = ⌊L/2⌋`). -/
abbrev SelScratch (c L : ℕ) : Type :=
  (Bits (Fin (L - L / 2)) ⊕ Bits (Fin (L / 2))) ⊕
    (Bits (Fin c) ⊕
      ((Bits (Fin (L - L / 2)) × Bits (Fin c)) ⊕
        ((Bits (Fin (L / 2)) × Fin 2) ⊕ Unit)))

/-- All temporary wires of the common `SEL_bin` layout: two internal mode wires, classical
mode-lookup scratch, and the inner `selS` temporaries. -/
abbrev SelTW (c L t_cs : ℕ) : Type := (Fin 2 ⊕ SelScratch c L) ⊕ Fin t_cs

/-- Wires visible to the inner `modeSelect` circuit before adding `Fin t_cs`. -/
abbrev SelMid (c L : ℕ) (R : Type) : Type := SelPW c L R ⊕ (Fin 2 ⊕ SelScratch c L)

/-- Full wire set of the `SEL_bin` circuit before numbering temporaries. -/
abbrev SelAllW (c L : ℕ) (R : Type) (t_cs : ℕ) : Type := SelPW c L R ⊕ SelTW c L t_cs

/-- Fixed temporary-qubit count of the common `SEL_bin` circuit layout (depending only on
data qubit count `q`, control width `c`, and list length `m` — independent of `xs` and `op`). -/
noncomputable def selTemp (q c m : ℕ) : ℕ :=
  Fintype.card (SelTW c (Nat.clog 2 m) (Fintype.card (TWRt q (Nat.clog 2 m))))

section SelBinWrapper

variable {c L m : ℕ} {R : Type} [Fintype R] [DecidableEq R] {t_cs : ℕ}

private def waW (i : Fin c) : SelAllW c L R t_cs := .inl (.inl i)
private def wyW (i : Fin L) : SelAllW c L R t_cs := .inl (.inr (.inl i))
private def wyrW (i : Fin (L - L / 2)) : SelAllW c L R t_cs :=
  wyW (finCongr (splitL L) (Fin.castAdd (L / 2) i))
private def wycW (i : Fin (L / 2)) : SelAllW c L R t_cs :=
  wyW (finCongr (splitL L) (Fin.natAdd (L - L / 2) i))
private def wmuW (b : Fin 2) : SelAllW c L R t_cs := .inr (.inl (.inl b))
private def wiRW (u : Bits (Fin (L - L / 2))) : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inl (.inl u))))
private def wiCW (v : Bits (Fin (L / 2))) : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inl (.inr v))))
private def wiAW (a : Bits (Fin c)) : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inr (.inl a))))
private def wiGW (p : Bits (Fin (L - L / 2)) × Bits (Fin c)) : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inr (.inr (.inl p)))))
private def wwdW (q : Bits (Fin (L / 2)) × Fin 2) : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inr (.inr (.inr (.inl q))))))
private def wauxW : SelAllW c L R t_cs :=
  .inr (.inl (.inr (.inr (.inr (.inr (.inr ()))))))
private def wcsTW (k : Fin t_cs) : SelAllW c L R t_cs := .inr (.inr k)

private def wEmbMid : SelMid c L R → SelAllW c L R t_cs
  | .inl p => .inl p
  | .inr x => .inr (.inl x)

private def wHMid : Fin 2 ⊕ (Fin L ⊕ R) → SelMid c L R
  | .inl b => .inr (.inl b)
  | .inr (.inl i) => .inl (.inr (.inl i))
  | .inr (.inr r) => .inl (.inr (.inr r))

private def wPlaceCS : (Fin 2 ⊕ (Fin L ⊕ R)) ⊕ Fin t_cs → SelAllW c L R t_cs
  | .inl x => wEmbMid (wHMid x)
  | .inr k => wcsTW k

private lemma wEmbMid_inj : Function.Injective (wEmbMid (c := c) (L := L) (R := R) (t_cs := t_cs)) := by
  rintro (p | x) (q | y) h <;> simp [wEmbMid] at h <;> subst h <;> rfl

private lemma wHMid_inj : Function.Injective (wHMid (c := c) (L := L) (R := R)) := by
  rintro (b | (i | r)) (b' | (i' | r')) h <;> simp [wHMid] at h <;> subst h <;> rfl

private lemma wPlaceCS_inj :
    Function.Injective (wPlaceCS (c := c) (L := L) (R := R) (t_cs := t_cs)) := by
  rintro (x | k) (x' | k') h
  · exact congrArg Sum.inl (wHMid_inj (wEmbMid_inj h))
  · cases x with
    | inl b => simp [wPlaceCS, wEmbMid, wHMid, wcsTW] at h
    | inr s => cases s <;> simp [wPlaceCS, wEmbMid, wHMid, wcsTW] at h
  · cases x' with
    | inl b => simp [wPlaceCS, wEmbMid, wHMid, wcsTW] at h
    | inr s => cases s <;> simp [wPlaceCS, wEmbMid, wHMid, wcsTW] at h
  · simp only [wPlaceCS, wcsTW, Sum.inr.injEq] at h; exact congrArg Sum.inr h

private lemma wireCompat_wPlaceCS :
    WireCompat (wPlaceCS (c := c) (L := L) (R := R) (t_cs := t_cs)) Sum.inl wEmbMid wHMid where
  inj_f := wPlaceCS_inj
  inj_i₁ := Sum.inl_injective
  inj_i₂ := wEmbMid_inj
  inj_h := wHMid_inj
  comm _ := rfl
  temp a ha := by
    rcases a with x | k
    · exact absurd ⟨x, rfl⟩ ha
    · rintro ⟨q, hq⟩; cases q <;> simp [wPlaceCS, wEmbMid, wcsTW] at hq

private lemma append_wyrW_wycW (z : Bits (SelAllW c L R t_cs)) :
    Fin.append (z ∘ wyrW) (z ∘ wycW) ∘ (finCongr (splitL L)).symm = z ∘ wyW := by
  have h := Fin.append_castAdd_natAdd
    (f := fun k : Fin (L - L / 2 + L / 2) => z (wyW (finCongr (splitL L) k)))
  funext i
  have hi := congrFun h ((finCongr (splitL L)).symm i)
  change Fin.append (fun j => z (wyW (finCongr (splitL L) (Fin.castAdd (L / 2) j))))
      (fun j => z (wyW (finCongr (splitL L) (Fin.natAdd (L - L / 2) j))))
      ((finCongr (splitL L)).symm i) = z (wyW i)
  simpa using hi

private def wModeTable (op : Fin m → Bits (Fin c) → Mode3) :
    Bits (Fin (Nat.clog 2 m - Nat.clog 2 m / 2)) →
    Bits (Fin (Nat.clog 2 m / 2)) → Bits (Fin c) → Bits (Fin 2) :=
  fun r col a => modeBitsOf op a ((Fin.append r col) ∘ (finCongr (splitL (Nat.clog 2 m))).symm)

private noncomputable def wModePrep (op : Fin m → Bits (Fin c) → Mode3) :
    List (Gate (SelAllW c (Nat.clog 2 m) R t_cs)) :=
  Circ.decoder (Nat.clog 2 m - Nat.clog 2 m / 2) wyrW wiRW ++
  Circ.decoder (Nat.clog 2 m / 2) wycW wiCW ++
  Ext.gPrep waW wiRW wiAW wiGW ++
  Ext.extRead (wModeTable op) wiGW wiCW wwdW wauxW wmuW

private lemma wPrepOK :
    Ext.PrepOK (waW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)) wiRW wiAW wiGW where
  e_inj _ _ h := by simpa [wiAW] using h
  g_inj _ _ h := by simpa [wiGW] using h
  yi_e _ _ := by simp [waW, wiAW]
  R_e _ _ := by simp [wiRW, wiAW]
  R_g _ _ := by simp [wiRW, wiGW]
  e_g _ _ := by simp [wiAW, wiGW]

private lemma wReadOK :
    Ext.ReadOK (wiGW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))
      wiCW wwdW wauxW wmuW where
  wd_inj _ _ h := by simpa [wwdW] using h
  tg_inj _ _ h := by simpa [wmuW] using h
  g_wd _ _ := by simp [wiGW, wwdW]
  g_aux _ := by simp [wiGW, wauxW]
  wd_aux _ := by simp [wwdW, wauxW]
  C_wd _ _ := by simp [wiCW, wwdW]
  C_tg _ _ := by simp [wiCW, wmuW]
  wd_tg _ _ := by simp [wwdW, wmuW]
  g_tg _ _ := by simp [wiGW, wmuW]
  aux_tg _ := by simp [wauxW, wmuW]

private lemma wModePrep_classical (op : Fin m → Bits (Fin c) → Mode3) :
    ∀ g ∈ wModePrep (R := R) (t_cs := t_cs) op, Circ.Classical g := by
  intro g hg
  simp only [wModePrep, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Ext.gPrep_classical _ _ _ _ g hg
  · exact Ext.extRead_classical _ _ _ _ _ _ g hg

private lemma mem_elem_of_ofList {ι : Type*} [DecidableEq ι] {gs : List (Gate ι)}
    (h : (Circ.ofList gs).Elem) : ∀ g ∈ gs, g.Elem := by
  induction gs with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    rcases List.mem_cons.1 hg' with rfl | hg''
    · exact h.1
    · exact ih h.2 g' hg''

private lemma wModePrep_elem (op : Fin m → Bits (Fin c) → Mode3) :
    ∀ g ∈ wModePrep (R := R) (t_cs := t_cs) op, g.Elem := by
  intro g hg
  simp only [wModePrep, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact Ext.elem_decoder _ _ _ (fun _ _ h => by simpa [wiRW] using h)
      (fun _ _ => by simp [wyrW, wyW, wiRW]) g hg
  · exact Ext.elem_decoder _ _ _ (fun _ _ h => by simpa [wiCW] using h)
      (fun _ _ => by simp [wycW, wyW, wiCW]) g hg
  · exact mem_elem_of_ofList (Ext.elem_gPrep waW wiRW wiAW wiGW (wPrepOK (c := c) (m := m))) g hg
  · exact mem_elem_of_ofList
      (Ext.elem_extRead (wModeTable op) wiGW wiCW wwdW wauxW wmuW (wReadOK (c := c) (m := m))) g hg

private lemma frame_wModePrep (op : Fin m → Bits (Fin c) → Mode3) :
    Circ.Frame (wModePrep (R := R) (t_cs := t_cs) op) fun w =>
      (∃ i, waW i = w) ∨ (∃ i, wyW i = w) ∨ ∃ x, Sum.inr (Sum.inl x) = w := by
  refine Circ.Frame.append (Circ.Frame.append (Circ.Frame.append ?_ ?_) ?_) ?_
  · refine (Circ.decoder_frame _ _ _).mono fun w hw => ?_
    rcases hw with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · refine (Circ.decoder_frame _ _ _).mono fun w hw => ?_
    rcases hw with ⟨i, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · refine (Ext.frame_gPrep _ _ _ _).mono fun w hw => ?_
    rcases hw with ⟨i, rfl⟩ | ⟨u, rfl⟩ | ⟨a, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · refine (Ext.frame_extRead _ _ _ _ _ _).mono fun w hw => ?_
    rcases hw with ⟨p, rfl⟩ | ⟨v, rfl⟩ | ⟨q, rfl⟩ | rfl | ⟨b, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

private lemma targets_wModePrep (op : Fin m → Bits (Fin c) → Mode3) :
    ∀ g ∈ wModePrep (R := R) (t_cs := t_cs) op, ∀ w ∈ g.targets,
      ∃ x, Sum.inr (Sum.inl x) = w := by
  intro g hg w hw
  simp only [wModePrep, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨u, rfl⟩ := Circ.decoder_targets _ _ _ g hg w hw; exact ⟨_, rfl⟩
  · obtain ⟨v, rfl⟩ := Circ.decoder_targets _ _ _ g hg w hw; exact ⟨_, rfl⟩
  · simp only [Ext.gPrep, List.mem_append] at hg
    rcases hg with hg | hg
    · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg w hw; exact ⟨_, rfl⟩
    · simp only [Ext.gLayer, Ext.tofList, List.mem_map] at hg
      obtain ⟨p, -, rfl⟩ := hg; simp only [Gate.targets, List.mem_singleton] at hw
      exact ⟨_, hw.symm⟩
  · simp only [Ext.extRead, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · rcases Gray.mem_xorMap _ _ _ _ _ g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;>
        simp only [Gate.targets, List.mem_singleton] at hw
      · exact ⟨_, hw.symm⟩
      · exact ⟨_, hw.symm⟩
    · simp only [Ext.selLayer, Ext.tofList, List.mem_map] at hg
      obtain ⟨q, -, rfl⟩ := hg; simp only [Gate.targets, List.mem_singleton] at hw
      exact ⟨_, hw.symm⟩
    · rcases Gray.mem_xorMap _ _ _ _ _ g hg with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;>
        simp only [Gate.targets, List.mem_singleton] at hw
      · exact ⟨_, hw.symm⟩
      · exact ⟨_, hw.symm⟩

private lemma listFn_wModePrep_inl (op : Fin m → Bits (Fin c) → Mode3)
    (z : Bits (SelAllW c (Nat.clog 2 m) R t_cs)) (p : SelPW c (Nat.clog 2 m) R) :
    Circ.listFn (wModePrep op) z (.inl p) = z (.inl p) :=
  Circ.listFn_apply_of_not_target z _ fun g hg hw => by
    obtain ⟨x, hx⟩ := targets_wModePrep op g hg _ hw; cases hx

private lemma listFn_wModePrep_csTW (op : Fin m → Bits (Fin c) → Mode3)
    (z : Bits (SelAllW c (Nat.clog 2 m) R t_cs)) (k : Fin t_cs) :
    Circ.listFn (wModePrep op) z (wcsTW k) = z (wcsTW k) :=
  Circ.listFn_apply_of_not_target z _ fun g hg hw => by
    obtain ⟨x, hx⟩ := targets_wModePrep op g hg _ hw; simp [wcsTW] at hx

private lemma listFn_wModePrep_muW (op : Fin m → Bits (Fin c) → Mode3)
    (z : Bits (SelAllW c (Nat.clog 2 m) R t_cs)) (hz : ∀ t, z (.inr t) = false) (b : Fin 2) :
    Circ.listFn (wModePrep op) z (wmuW b) = modeBitsOf op (z ∘ waW) (z ∘ wyW) b := by
  obtain ⟨dR, dRo⟩ := Circ.listFn_decoder (Nat.clog 2 m - Nat.clog 2 m / 2)
    (wyrW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))
    wiRW (fun _ _ h => by simpa [wiRW] using h) (fun _ _ => by simp [wyrW, wyW, wiRW]) z
    (fun _ => hz _)
  set z₁ := Circ.listFn (Circ.decoder (Nat.clog 2 m - Nat.clog 2 m / 2)
    (wyrW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)) wiRW) z
  have hC₁ : ∀ v, z₁ (wiCW v) = false := fun v => by
    rw [dRo _ (fun _ => by simp [wiRW, wiCW])]; exact hz _
  obtain ⟨dC, dCo⟩ := Circ.listFn_decoder (Nat.clog 2 m / 2)
    (wycW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))
    wiCW (fun _ _ h => by simpa [wiCW] using h) (fun _ _ => by simp [wycW, wyW, wiCW]) z₁ hC₁
  set z₂ := Circ.listFn (Circ.decoder (Nat.clog 2 m / 2)
    (wycW (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)) wiCW) z₁
  have hOff₂ : ∀ w, (∀ u, wiRW u ≠ w) → (∀ v, wiCW v ≠ w) → z₂ w = z w := fun w h1 h2 => by
    rw [dCo w h2, dRo w h1]
  have e_yr : z₂ ∘ wyrW = z ∘ wyrW :=
    funext fun i => hOff₂ _ (fun _ => by simp [wyrW, wyW, wiRW]) (fun _ => by simp [wyrW, wyW, wiCW])
  have e_yc : z₂ ∘ wycW = z ∘ wycW :=
    funext fun i => hOff₂ _ (fun _ => by simp [wycW, wyW, wiRW]) (fun _ => by simp [wycW, wyW, wiCW])
  have e_yc₁ : z₁ ∘ wycW = z ∘ wycW :=
    funext fun i => dRo _ (fun _ => by simp [wycW, wyW, wiRW])
  have e_a : z₂ ∘ waW = z ∘ waW :=
    funext fun i => hOff₂ _ (fun _ => by simp [waW, wiRW]) (fun _ => by simp [waW, wiCW])
  have hR₂ : ∀ u, z₂ (wiRW u) = decide (z₂ ∘ wyrW = u) := fun u => by
    rw [dCo _ (fun _ => by simp [wiRW, wiCW]), dR u, e_yr]
  have hC₂ : ∀ v, z₂ (wiCW v) = decide (z₂ ∘ wycW = v) := fun v => by
    rw [dC v, e_yc₁, e_yc]
  have hA₂ : ∀ a, z₂ (wiAW a) = false := fun a => by
    rw [hOff₂ _ (fun _ => by simp [wiRW, wiAW]) (fun _ => by simp [wiCW, wiAW])]; exact hz _
  have hG₂ : ∀ p, z₂ (wiGW p) = false := fun p => by
    rw [hOff₂ _ (fun _ => by simp [wiRW, wiGW]) (fun _ => by simp [wiCW, wiGW])]; exact hz _
  have hwd₂ : ∀ q, z₂ (wwdW q) = false := fun q => by
    rw [hOff₂ _ (fun _ => by simp [wiRW, wwdW]) (fun _ => by simp [wiCW, wwdW])]; exact hz _
  have haux₂ : z₂ wauxW = false := by
    rw [hOff₂ _ (fun _ => by simp [wiRW, wauxW]) (fun _ => by simp [wiCW, wauxW])]; exact hz _
  have hmu₂ : z₂ (wmuW b) = false := by
    rw [hOff₂ _ (fun _ => by simp [wiRW, wmuW]) (fun _ => by simp [wiCW, wmuW])]; exact hz _
  have hGood := Ext.readGood_gPrep (wPrepOK (c := c) (m := m) (R := R) (t_cs := t_cs))
    (yr := wyrW) (yc := wycW) (C := wiCW) (wd := wwdW) (aux := wauxW)
    (fun v hv => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;>
        exact ⟨fun _ => by simp [wyrW, wycW, wyW, waW, wiCW, wwdW, wauxW, wiAW],
          fun _ => by simp [wyrW, wycW, wyW, waW, wiCW, wwdW, wauxW, wiGW]⟩)
    z₂ hA₂ hG₂ hR₂ hC₂ hwd₂ haux₂
  set z₃ := Circ.listFn (Ext.gPrep waW wiRW wiAW wiGW) z₂
  obtain ⟨-, -, g3o⟩ := Ext.listFn_gPrep (wPrepOK (c := c) (m := m) (R := R) (t_cs := t_cs))
    z₂ hA₂ hG₂
  have e_yr₃ : z₃ ∘ wyrW = z ∘ wyrW := by
    rw [← e_yr]
    exact funext fun i => g3o _ (fun _ => by simp [wyrW, wyW, wiAW]) (fun _ => by simp [wyrW, wyW, wiGW])
  have e_yc₃ : z₃ ∘ wycW = z ∘ wycW := by
    rw [← e_yc]
    exact funext fun i => g3o _ (fun _ => by simp [wycW, wyW, wiAW]) (fun _ => by simp [wycW, wyW, wiGW])
  have e_a₃ : z₃ ∘ waW = z ∘ waW := by
    rw [← e_a]
    exact funext fun i => g3o _ (fun _ => by simp [waW, wiAW]) (fun _ => by simp [waW, wiGW])
  have hmu₃ : z₃ (wmuW b) = false := by
    change Circ.listFn (Ext.gPrep waW wiRW wiAW wiGW) z₂ (wmuW b) = false
    rw [g3o _ (fun _ => by simp [wmuW, wiAW]) (fun _ => by simp [wmuW, wiGW]), hmu₂]
  have hfn : Circ.listFn (wModePrep op) z =
      Circ.listFn (Ext.extRead (wModeTable op) wiGW wiCW wwdW wauxW wmuW) z₃ := by
    simp only [wModePrep, Circ.listFn_append, Function.comp_apply]; rfl
  rw [hfn, Ext.listFn_extRead_tg (wReadOK (c := c) (m := m) (R := R) (t_cs := t_cs))
    z₃ hGood b, hmu₃, Bool.false_xor, e_yr₃, e_yc₃, e_a₃, wModeTable, append_wyrW_wycW]

/-- Wrapped `SEL_bin` circuit before renumbering temporaries. -/
noncomputable def wrapSelBin (op : Fin m → Bits (Fin c) → Mode3)
    (cs : Circ ((Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕ R)) ⊕ Fin t_cs)) :
    Circ (SelAllW c (Nat.clog 2 m) R t_cs) :=
  (Circ.ofList (wModePrep op)).seq
    ((cs.map wPlaceCS).seq (Circ.ofList (wModePrep op).reverse))

private lemma records_wrapSelBin (hm : 0 < m) (W : Fin m → Op R)
    (op : Fin m → Bits (Fin c) → Mode3)
    {cs : Circ ((Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕ R)) ⊕ Fin t_cs)} {γ : List ℝ}
    (hcs : RecordsAre cs (cleanEmb (Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕ R)) (Fin t_cs))
      (cleanEmb (Fin 2 ⊕ (Fin (Nat.clog 2 m) ⊕ R)) (Fin t_cs))
      (modeSelect (padList hm W)) γ) :
    RecordsAre (wrapSelBin op cs)
      (cleanEmb (SelPW c (Nat.clog 2 m) R) (SelTW c (Nat.clog 2 m) t_cs))
      (cleanEmb (SelPW c (Nat.clog 2 m) R) (SelTW c (Nat.clog 2 m) t_cs))
      (selBinOp W op) γ := by
  let P := SelPW c (Nat.clog 2 m) R
  let T := SelTW c (Nat.clog 2 m) t_cs
  let E : Matrix (Bits (SelAllW c (Nat.clog 2 m) R t_cs)) (Bits P) ℂ := cleanEmb P T
  have hE : E = bemb (zeroExt Sum.inl) := cleanEmb_eq P T
  have hcs' : RecordsAre (cs.map (wPlaceCS (c := c)))
      (bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))))
      (bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))))
      (liftOp (wHMid (c := c)) (modeSelect (padList hm W))) γ := by
    rw [cleanEmb_eq] at hcs
    exact records_map_wireCompat (wireCompat_wPlaceCS (c := c)) hcs
  let fMid : Bits P → Bits (SelMid c (Nat.clog 2 m) R) := fun k =>
    Circ.listFn (wModePrep (R := R) (t_cs := t_cs) op) (zeroExt Sum.inl k) ∘ wEmbMid
  have hZeroInl : ∀ (k : Bits P) (t : T), zeroExt Sum.inl k (.inr t) = false := fun k t =>
    zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; cases hp)
  have hZeroMid : ∀ k : Bits P,
      zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)) (fMid k) =
        Circ.listFn (wModePrep op) (zeroExt Sum.inl k) := by
    intro k; funext w
    rcases w with p | (x | kt)
    · exact zeroExt_apply_image wEmbMid_inj (fMid k) (.inl p)
    · exact zeroExt_apply_image wEmbMid_inj (fMid k) (.inr x)
    · have hnot : ¬∃ q : SelMid c (Nat.clog 2 m) R, wEmbMid q = .inr (.inr kt) := by
        rintro ⟨q, hq⟩; cases q <;> simp [wEmbMid] at hq
      rw [zeroExt_apply_of_not_mem _ _ hnot]
      change false = Circ.listFn (wModePrep op) (zeroExt Sum.inl k) (wcsTW kt)
      rw [listFn_wModePrep_csTW]
      exact (hZeroInl k (.inr kt)).symm
  have hPrepE : Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op) * E =
      bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs))) *
        bemb fMid := by
    rw [hE, Circ.listOp_classical _ (wModePrep_classical op), bemb, mono_mul_mono,
      bemb_mul_bemb, bemb]
    congr 1
    · funext k; exact (hZeroMid k).symm
    · funext k; exact mul_one 1
  have hfInl : ∀ (k : Bits P) (p : P), fMid k (.inl p) = k p := fun k p => by
    change Circ.listFn (wModePrep op) (zeroExt Sum.inl k) (.inl p) = k p
    rw [listFn_wModePrep_inl, zeroExt_apply_image Sum.inl_injective]
  have hfMu : ∀ (k : Bits P) (b : Fin 2),
      fMid k (.inr (.inl b)) = modeBitsOf op (k ∘ Sum.inl) (k ∘ Sum.inr ∘ Sum.inl) b := by
    intro k b
    change Circ.listFn (wModePrep op) (zeroExt Sum.inl k) (wmuW b) = _
    rw [listFn_wModePrep_muW op _ (hZeroInl k) b]
    have ha : zeroExt (Sum.inl : P → SelAllW c (Nat.clog 2 m) R t_cs) k ∘ waW = k ∘ Sum.inl :=
      funext fun i => zeroExt_apply_image Sum.inl_injective k (.inl i)
    have hy : zeroExt (Sum.inl : P → SelAllW c (Nat.clog 2 m) R t_cs) k ∘ wyW =
        k ∘ Sum.inr ∘ Sum.inl :=
      funext fun i => zeroExt_apply_image Sum.inl_injective k (.inr (.inl i))
    rw [ha, hy]
  have hfIndepR : ∀ (k₁ k₂ : Bits P),
      k₁ ∘ Sum.inl = k₂ ∘ Sum.inl → k₁ ∘ Sum.inr ∘ Sum.inl = k₂ ∘ Sum.inr ∘ Sum.inl →
      ∀ x : Fin 2 ⊕ SelScratch c (Nat.clog 2 m), fMid k₁ (.inr x) = fMid k₂ (.inr x) := by
    intro k₁ k₂ ha hy x
    change Circ.listFn (wModePrep op) (zeroExt Sum.inl k₁) (.inr (.inl x)) =
      Circ.listFn (wModePrep op) (zeroExt Sum.inl k₂) (.inr (.inl x))
    apply Circ.listFn_congr_of_frame (frame_wModePrep op) _ _ _ _ (Or.inr (Or.inr ⟨x, rfl⟩))
    intro w hw
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨x', rfl⟩
    · simp only [waW, zeroExt_apply_image Sum.inl_injective]; exact congrFun ha i
    · simp only [wyW, zeroExt_apply_image Sum.inl_injective]; exact congrFun hy i
    · rw [hZeroInl, hZeroInl]
  have hIntertwine :
      liftOp (wHMid (c := c) (L := Nat.clog 2 m) (R := R)) (modeSelect (padList hm W)) * bemb fMid =
        bemb fMid * selBinOp W op := by
    rw [modeSelect_eq_blk, Colour.liftOp_blk wHMid_inj, selBinOp_eq_blk]
    let rQ : R → SelMid c (Nat.clog 2 m) R := wHMid ∘ (Sum.inr ∘ Sum.inr)
    let rP : R → P := Sum.inr ∘ Sum.inr
    ext q k
    rw [mul_bemb_apply, bemb_mul_apply, Colour.blk_apply]
    have hRHS : (∑ k' : Bits P,
        if q = fMid k' then
          Colour.blk rP (fun z => selEntry W op (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl)) k' k
        else 0) =
        if q = fMid (q ∘ Sum.inl) then
          Colour.blk rP (fun z => selEntry W op (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl))
            (q ∘ Sum.inl) k
        else 0 := by
      rw [Finset.sum_eq_single (q ∘ Sum.inl)]
      · intro k' _ hk'; rw [if_neg]; intro hq; apply hk'; funext p
        have := congrFun hq (.inl p); simpa [hfInl] using this.symm
      · simp
    rw [hRHS, Colour.blk_apply]
    have hCond : AgreeOff rQ q (fMid k) ↔
        (q = fMid (q ∘ Sum.inl) ∧ AgreeOff rP (q ∘ Sum.inl) k) := by
      constructor
      · intro hag
        have hagP : AgreeOff rP (q ∘ Sum.inl) k := by
          intro p hp
          have h1 := hag (.inl p) (by rintro ⟨r, hr⟩; exact hp ⟨r, Sum.inl.inj hr⟩)
          simpa [Function.comp_apply, hfInl] using h1
        have ha : (q ∘ Sum.inl) ∘ Sum.inl = k ∘ Sum.inl :=
          funext fun i => hagP (.inl i) (by rintro ⟨r, hr⟩; cases hr)
        have hy : (q ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl = k ∘ Sum.inr ∘ Sum.inl :=
          funext fun i => hagP (.inr (.inl i)) (by rintro ⟨r, hr⟩; cases hr)
        refine ⟨funext fun w => ?_, hagP⟩
        rcases w with p | x
        · exact (hfInl (q ∘ Sum.inl) p).symm
        · have h1 := hag (.inr x) (by rintro ⟨r, hr⟩; cases hr)
          rw [h1, hfIndepR k (q ∘ Sum.inl) ha.symm hy.symm x]
      · rintro ⟨hq, hagP⟩ w hw
        have ha : (q ∘ Sum.inl) ∘ Sum.inl = k ∘ Sum.inl :=
          funext fun i => hagP (.inl i) (by rintro ⟨r, hr⟩; cases hr)
        have hy : (q ∘ Sum.inl) ∘ Sum.inr ∘ Sum.inl = k ∘ Sum.inr ∘ Sum.inl :=
          funext fun i => hagP (.inr (.inl i)) (by rintro ⟨r, hr⟩; cases hr)
        rcases w with p | x
        · rw [hfInl]; exact hagP p (fun ⟨r, hr⟩ => hw ⟨r, congrArg Sum.inl hr⟩)
        · rw [hq, hfIndepR (q ∘ Sum.inl) k ha hy x]
    by_cases hA : AgreeOff rQ q (fMid k)
    · obtain ⟨hq, hagP⟩ := hCond.1 hA
      rw [if_pos hA, if_pos hq, if_pos hagP]
      have hfMu' : (fMid k ∘ wHMid) ∘ Sum.inl =
          modeBitsOf op (k ∘ Sum.inl) (k ∘ Sum.inr ∘ Sum.inl) := funext fun b => hfMu k b
      have hfY' : (fMid k ∘ wHMid) ∘ Sum.inr ∘ Sum.inl = k ∘ Sum.inr ∘ Sum.inl :=
        funext fun i => hfInl k (.inr (.inl i))
      have hfR : fMid k ∘ rQ = k ∘ rP := funext fun r => hfInl k (rP r)
      have hqR : q ∘ rQ = (q ∘ Sum.inl) ∘ rP := rfl
      show modeOp (padList hm W ((fMid k ∘ wHMid) ∘ Sum.inr ∘ Sum.inl)) ((fMid k ∘ wHMid) ∘ Sum.inl)
          (q ∘ rQ) (fMid k ∘ rQ) =
        selEntry W op (k ∘ Sum.inl) (k ∘ Sum.inr ∘ Sum.inl) ((q ∘ Sum.inl) ∘ rP) (k ∘ rP)
      rw [hfMu', hfY', hfR, hqR, modeOp_padList_modeBitsOf]
    · rw [if_neg hA]
      by_cases hq : q = fMid (q ∘ Sum.inl)
      · rw [if_pos hq, if_neg (fun hagP => hA (hCond.2 ⟨hq, hagP⟩))]
      · rw [if_neg hq]
  have hRevInv : Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op).reverse *
      Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op) = 1 := by
    rw [Circ.listOp_classical _ (Circ.classical_reverse (wModePrep_classical op)),
      Circ.listOp_classical _ (wModePrep_classical op), mono_mul_mono, Circ.listFn_reverse_comp]
    simp only [mul_one]; exact mono_id_one
  have hRecs : (wrapSelBin op cs).recs =
      (cs.map (wPlaceCS (c := c))).recs.map fun Rr =>
        Circ.listOp (wModePrep op).reverse * Rr * Circ.listOp (wModePrep op) := by
    simp only [wrapSelBin, Circ.recs_seq, Circ.recs_ofList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    induction (cs.map (wPlaceCS (c := c))).recs with
    | nil => rfl
    | cons Rr l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Matrix.mul_assoc] at ih ⊢
      congr 1
  unfold RecordsAre at hcs' ⊢
  rw [hRecs, List.forall₂_map_left_iff]
  refine hcs'.imp fun Rr g hRg => ?_
  have h1 : Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op).reverse * Rr *
        Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op) * E =
      Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op).reverse *
        ((Rr * bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)))) *
          bemb fMid) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPrepE, ← Matrix.mul_assoc Rr]
  rw [h1, hRg, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc (bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)))),
    hIntertwine,
    ← Matrix.mul_assoc (bemb (zeroExt (wEmbMid (c := c) (L := Nat.clog 2 m) (R := R) (t_cs := t_cs)))),
    ← hPrepE,
    ← Matrix.mul_assoc (Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op).reverse),
    ← Matrix.mul_assoc (Circ.listOp (wModePrep (R := R) (t_cs := t_cs) op).reverse),
    hRevInv, Matrix.one_mul]

/-- **Common-layout `SEL_bin` circuit** on the fixed wire type
`((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork |D|)))) ⊕ Fin (selTemp |D| c m))`,
parameterized solely by the classical program list `xs : Fin m → FDesc ...` and mode table
`op : Fin m → Bits (Fin c) → Mode3`. -/
noncomputable def selBinCirc (D : Type) [Fintype D] [DecidableEq D]
    (hl : 4095 ≤ Fintype.card D) (c : ℕ) {m : ℕ} (hm : 0 < m)
    (xs : Fin m → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
    (op : Fin m → Bits (Fin c) → Mode3) :
    Circ ((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
      Fin (selTemp (Fintype.card D) c m)) :=
  let cs := selS D hl (eDataX D hl) (ωX hl) (Nat.clog 2 m) (padList hm xs) (Fintype.equivFin _)
  (wrapSelBin op cs).map (Sum.map id (Fintype.equivFin _))

private lemma le_two_pow_clog_nat (m : ℕ) : m ≤ 2 ^ Nat.clog 2 m :=
  Nat.le_pow_clog (by norm_num) m

private lemma two_pow_clog_lt_two_mul {m : ℕ} (hm : 0 < m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm1
  · simp
  · have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hm1
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) hm1
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']; congr 1; omega
    simp only [Nat.pred_eq_sub_one] at hlt
    omega

private lemma gray_term_le_T_local (l L : ℕ) (hl : 1 ≤ l) :
    (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * 2) ≤
      4 * (((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L)) := by
  have hpow : (2 : ℝ) ^ (L / 2 + 1) ≤ (2 : ℝ) ^ (L / 2) * 2 := by rw [pow_succ]
  have hlog : ((L / 2 + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * 2) :=
    Level.le_logb_two_add hpow
  have hmax : max (1 : ℝ) ((L / 2 : ℕ) : ℝ) ≤ ((L / 2 + 1 : ℕ) : ℝ) := by
    push_cast; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (L / 2)]) (by linarith)
  have hm0 : (0 : ℝ) < max 1 ((L / 2 : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ (L / 2) * 2) ≤
      (2 : ℝ) ^ L / max 1 ((L / 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hm0 (hmax.trans hlog)
  have hn : (l : ℝ) + 1 ≤ ((2 : ℝ) ^ l) ^ 2 := by
    have hnd := Level.n_le_d l hl
    have hd1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    nlinarith
  have h2 : (2 : ℝ) ^ L / max 1 ((L / 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ L * ((2 : ℝ) ^ l) ^ 2 / (((l : ℝ) + 1) * max 1 ((L / 2 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ hm0 (by positivity)]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ L * max 1 ((L / 2 : ℕ) : ℝ) := by positivity
    calc (2 : ℝ) ^ L * (((l : ℝ) + 1) * max 1 ((L / 2 : ℕ) : ℝ))
        = ((2 : ℝ) ^ L * max 1 ((L / 2 : ℕ) : ℝ)) * ((l : ℝ) + 1) := by ring
      _ ≤ ((2 : ℝ) ^ L * max 1 ((L / 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ l) ^ 2 :=
          mul_le_mul_of_nonneg_left hn this
      _ = (2 : ℝ) ^ L * ((2 : ℝ) ^ l) ^ 2 * max 1 ((L / 2 : ℕ) : ℝ) := by ring
  exact h1.trans (h2.trans (Level.abSum_div_le_T l L hl))

private lemma T_clog_le_two_T_local (l : ℕ) {m : ℕ} (hm : 0 < m) :
    ((2 : ℝ) ^ l) ^ 2 * 2 ^ Nat.clog 2 m / Real.logb 2 (2 + 2 ^ l * 2 ^ Nat.clog 2 m) ≤
      2 * (((2 : ℝ) ^ l) ^ 2 * m / Real.logb 2 (2 + 2 ^ l * m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmL : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast le_two_pow_clog_nat m
  have hLm : (2 : ℝ) ^ Nat.clog 2 m ≤ 2 * m := by
    have := two_pow_clog_lt_two_mul hm
    have h : ((2 ^ Nat.clog 2 m : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at h; exact h
  have hd1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hlog0 : 0 < Real.logb 2 (2 + 2 ^ l * m) := Real.logb_pos (by norm_num) (by nlinarith)
  have hlog : Real.logb 2 (2 + 2 ^ l * m) ≤ Real.logb 2 (2 + 2 ^ l * 2 ^ Nat.clog 2 m) :=
    Real.logb_le_logb_of_le (by norm_num) (by nlinarith) (by nlinarith)
  calc ((2 : ℝ) ^ l) ^ 2 * 2 ^ Nat.clog 2 m / Real.logb 2 (2 + 2 ^ l * 2 ^ Nat.clog 2 m)
      ≤ ((2 : ℝ) ^ l) ^ 2 * (2 * m) / Real.logb 2 (2 + 2 ^ l * m) := by gcongr
    _ = 2 * (((2 : ℝ) ^ l) ^ 2 * m / Real.logb 2 (2 + 2 ^ l * m)) := by ring

set_option maxHeartbeats 400000 in
/-- **Common-layout `SEL_bin` specification**: for every control width `c`, there is `C > 0`
such that for every `D` (`|D| ≥ 4095`), every `m ≥ 1`, every list `xs : Fin m → FDesc ...`,
and every mode table `op`, `selBinCirc` is elementary on the fixed wire type with `selTemp |D| c m`
temporaries, satisfies `RecordsAre ... (selBinOp (progUnitX ∘ xs) op) (layoutWeights |D|)` with
fixed record weights independent of `(xs, op)`, and achieves `T_of, W ≤ C d √m` and
`G ≤ C d² m / log₂(2 + d m)`. -/
theorem selBinCirc_spec (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Type) [Fintype D] [DecidableEq D] (hl : 4095 ≤ Fintype.card D)
        (m : ℕ) (hm : 0 < m)
        (xs : Fin m → FDesc (walshFam (Fintype.card D)) (kk (Fintype.card D) + 1))
        (op : Fin m → Bits (Fin c) → Mode3),
        (selBinCirc D hl c hm xs op).Elem ∧
        RecordsAre (selBinCirc D hl c hm xs op)
          (cleanEmb (Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))))
            (Fin (selTemp (Fintype.card D) c m)))
          (cleanEmb (Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork (Fintype.card D)))))
            (Fin (selTemp (Fintype.card D) c m)))
          (selBinOp (fun j => progUnitX (xs j)) op)
          (layoutWeights (Fintype.card D)) ∧
        ((selBinCirc D hl c hm xs op).tofCount : ℝ) ≤
          C * ((2 : ℝ) ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (concWork (Fintype.card D))))) ⊕
            Fin (selTemp (Fintype.card D) c m)) : ℝ) ≤
          C * ((2 : ℝ) ^ Fintype.card D * Real.sqrt m) ∧
        ((selTemp (Fintype.card D) c m + (selBinCirc D hl c hm xs op).opCount : ℕ) : ℝ) ≤
          C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * m /
            Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D * m)) := by
  obtain ⟨Csel, hCsel⟩ := selS_bounds
  let C0 : ℝ := max Csel 1
  refine ⟨2 * C0 + 1600 * (2 : ℝ) ^ c, by positivity, fun D _ _ hl m hm xs op => ?_⟩
  let l := Fintype.card D
  let L := Nat.clog 2 m
  let Lr := L - L / 2
  let Lc := L / 2
  let cs := selS D hl (eDataX D hl) (ωX hl) L (padList hm xs) (Fintype.equivFin _)
  obtain ⟨hEcs, -, -, -, -⟩ := selS_spec D hl (eDataX D hl) (ωX hl) L (padList hm xs) (Fintype.equivFin _)
  obtain ⟨hTcs, hWcs, hOcs⟩ := hCsel D hl (eDataX D hl) (ωX hl) L (padList hm xs) (Fintype.equivFin _)
  have hElemRaw : (wrapSelBin op cs).Elem :=
    Circ.Elem.seq (Circ.elem_ofList (wModePrep_elem op))
      (Circ.Elem.seq (hEcs.map wPlaceCS_inj)
        (Circ.elem_ofList fun g hg => wModePrep_elem op g (List.mem_reverse.1 hg)))
  have hElem : (selBinCirc D hl c hm xs op).Elem :=
    hElemRaw.map (Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩)
  have hRec : RecordsAre (selBinCirc D hl c hm xs op)
      (cleanEmb (Fin c ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) (Fin (selTemp l c m)))
      (cleanEmb (Fin c ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) (Fin (selTemp l c m)))
      (selBinOp (fun j => progUnitX (xs j)) op) (layoutWeights l) := by
    have h1 := selS_records D hl (eDataX D hl) (ωX hl) L (padList hm xs) (Fintype.equivFin _)
    have hpad : (fun y => liftOp (eIfaceS D (eDataX D hl) (ωX hl))
          (decU hl (kk l + 1) (padList hm xs y))) =
        padList hm (fun j => progUnitX (xs j)) := by
      funext y
      unfold padList
      split_ifs <;> exact (finCoreX_unit walshFam absSupply_walshFam D hl _).symm
    rw [hpad] at h1
    have h2 := records_wrapSelBin hm (fun j => progUnitX (xs j)) op h1
    have hw : WireCompat
        (Sum.map id (Fintype.equivFin (SelTW c L (Fintype.card (TWRt l L)))) :
          SelAllW c L (D ⊕ Fin (concWork l)) (Fintype.card (TWRt l L)) →
          (Fin c ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) ⊕ Fin (selTemp l c m))
        Sum.inl Sum.inl id :=
      { inj_f := Sum.map_injective.2 ⟨Function.injective_id, (Fintype.equivFin _).injective⟩
        inj_i₁ := Sum.inl_injective
        inj_i₂ := Sum.inl_injective
        inj_h := Function.injective_id
        comm := fun _ => rfl
        temp := by
          rintro (p | t) ha
          · exact absurd ⟨p, rfl⟩ ha
          · rintro ⟨q, hq⟩; cases hq }
    rw [cleanEmb_eq] at h2 ⊢
    have h3 := records_map_wireCompat hw h2
    rwa [liftOp_id] at h3
  -- Resource bounds
  have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
  have hd1 : (1 : ℝ) ≤ (2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsqL : Real.sqrt ((2 : ℝ) ^ L) ≤ 2 * Real.sqrt m := by
    have h1 : (2 : ℝ) ^ L ≤ 2 * m := by
      have := two_pow_clog_lt_two_mul hm
      have h : ((2 ^ L : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h; exact h
    have hs2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    calc Real.sqrt ((2 : ℝ) ^ L) ≤ Real.sqrt (2 * m) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Real.sqrt m := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt m := mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
  have hLr : (2 : ℝ) ^ Lr ≤ 2 * Real.sqrt ((2 : ℝ) ^ L) := Level.two_pow_Lr_le L
  have hLc : (2 : ℝ) ^ Lc ≤ Real.sqrt ((2 : ℝ) ^ L) := Level.two_pow_Lc_le L
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ L) := Level.one_le_sqrt_two_pow L
  have hSum : (1 : ℝ) + (2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc ≤ 4 * Real.sqrt ((2 : ℝ) ^ L) := by linarith
  have hSumD : (1 : ℝ) + (2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc ≤
      4 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) := by
    have : Real.sqrt ((2 : ℝ) ^ L) ≤ (2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L) :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hd1
    linarith
  have hC0_ge : Csel ≤ C0 := le_max_left _ _
  have hC0_pos : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCardScr : Fintype.card (SelScratch c L) =
      2 ^ Lr + 2 ^ Lc + 2 ^ c + 2 ^ Lr * 2 ^ c + 2 ^ Lc * 2 + 1 := by
    simp only [SelScratch, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_unit]; ring
  have hTofPrep : (Circ.ofList (wModePrep (R := D ⊕ Fin (concWork l))
      (t_cs := Fintype.card (TWRt l L)) op)).tofCount =
      (2 ^ Lr - 1) + (2 ^ Lc - 1) + ((2 ^ c - 1) + 2 ^ Lr * 2 ^ c) + 2 ^ Lc * 2 := by
    simp only [wModePrep, Circ.tofCount_ofList, List.map_append, List.sum_append]
    rw [XorLk.tof_decoder, XorLk.tof_decoder, ← Circ.tofCount_ofList, Ext.tofCount_gPrep,
      ← Circ.tofCount_ofList, Ext.tofCount_extRead]
  refine ⟨hElem, hRec, ?_, ?_, ?_⟩
  · -- Toffoli count
    have hT : (selBinCirc D hl c hm xs op).tofCount =
        cs.tofCount + 2 * (Circ.ofList (wModePrep (R := D ⊕ Fin (concWork l))
          (t_cs := Fintype.card (TWRt l L)) op)).tofCount := by
      simp only [selBinCirc, wrapSelBin, Circ.tofCount_map, Circ.tofCount_seq, Circ.tofCount_ofList,
        List.map_reverse, List.sum_reverse, cs]
      ring
    rw [hT, hTofPrep]
    have hsub1 : ((2 ^ Lr - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Lr := by exact_mod_cast Nat.sub_le (2 ^ Lr) 1
    have hsub2 : ((2 ^ Lc - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Lc := by exact_mod_cast Nat.sub_le (2 ^ Lc) 1
    have hsub3 : ((2 ^ c - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast Nat.sub_le (2 ^ c) 1
    have hcsT : (cs.tofCount : ℝ) ≤ C0 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) :=
      hTcs.trans (mul_le_mul_of_nonneg_right hC0_ge (by positivity))
    have h2 : ((cs.tofCount + 2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1) + ((2 ^ c - 1) + 2 ^ Lr * 2 ^ c) +
        2 ^ Lc * 2) : ℕ) : ℝ) ≤ (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) := by
      push_cast
      have hm1' : (2 : ℝ) ^ Lr ≤ (2 : ℝ) ^ Lr * (2 : ℝ) ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      have hm2' : (2 : ℝ) ^ Lc ≤ (2 : ℝ) ^ Lc * (2 : ℝ) ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      nlinarith only [hcsT, hsub1, hsub2, hsub3, hm1', hm2', hSumD, h2c, hd1, hsq1]
    calc ((cs.tofCount + 2 * ((2 ^ Lr - 1) + (2 ^ Lc - 1) + ((2 ^ c - 1) + 2 ^ Lr * 2 ^ c) +
            2 ^ Lc * 2) : ℕ) : ℝ)
        ≤ (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) := h2
      _ ≤ (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * (2 * Real.sqrt m)) := by
          gcongr
      _ = (2 * C0 + 48 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt m) := by ring
      _ ≤ (2 * C0 + 1600 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt m) := by gcongr; linarith
  · -- Width
    have hW : Fintype.card ((Fin c ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) ⊕ Fin (selTemp l c m)) =
        Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) ⊕ Fin (Fintype.card (TWRt l L))) +
          c + Fintype.card (SelScratch c L) := by
      simp only [selTemp, SelTW, Fintype.card_sum, Fintype.card_fin]; ring
    rw [hW, hCardScr]
    have hcsW : (Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) ⊕
        Fin (Fintype.card (TWRt l L))) : ℝ) ≤ C0 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) :=
      hWcs.trans (mul_le_mul_of_nonneg_right hC0_ge (by positivity))
    have hc_le : (c : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : ((Fintype.card ((Fin 2 ⊕ (Fin L ⊕ (D ⊕ Fin (concWork l)))) ⊕
        Fin (Fintype.card (TWRt l L))) + c +
        (2 ^ Lr + 2 ^ Lc + 2 ^ c + 2 ^ Lr * 2 ^ c + 2 ^ Lc * 2 + 1) : ℕ) : ℝ) ≤
        (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) := by
      push_cast
      have hm1' : (2 : ℝ) ^ Lr ≤ (2 : ℝ) ^ Lr * (2 : ℝ) ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      have hm2' : (2 : ℝ) ^ Lc ≤ (2 : ℝ) ^ Lc * (2 : ℝ) ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      have hSumDc : (2 : ℝ) ^ c + (2 : ℝ) ^ Lr * (2 : ℝ) ^ c + (2 : ℝ) ^ Lc * (2 : ℝ) ^ c ≤
          4 * ((2 : ℝ) ^ c * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L))) := by
        calc (2 : ℝ) ^ c + (2 : ℝ) ^ Lr * (2 : ℝ) ^ c + (2 : ℝ) ^ Lc * (2 : ℝ) ^ c
            = (1 + (2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ c := by ring
          _ ≤ (4 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L))) * (2 : ℝ) ^ c :=
              mul_le_mul_of_nonneg_right hSumD (by positivity)
          _ = 4 * ((2 : ℝ) ^ c * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L))) := by ring
      have hDistR : (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) =
          C0 * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) +
            24 * ((2 : ℝ) ^ c * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L))) := by ring
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) :=
        one_le_mul_of_one_le_of_one_le h2c (one_le_mul_of_one_le_of_one_le hd1 hsq1)
      have h0c : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
      have h0rc : (0 : ℝ) ≤ (2 : ℝ) ^ Lr * (2 : ℝ) ^ c := by positivity
      rw [hDistR]
      linarith only [hcsW, hc_le, hm1', hm2', hSumDc, h1le, h0c, h0rc]
    calc _ ≤ (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt ((2 : ℝ) ^ L)) := h2
      _ ≤ (C0 + 24 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * (2 * Real.sqrt m)) := by gcongr
      _ = (2 * C0 + 48 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt m) := by ring
      _ ≤ (2 * C0 + 1600 * (2 : ℝ) ^ c) * ((2 : ℝ) ^ l * Real.sqrt m) := by gcongr; linarith
  · -- Total operations
    have hl1 : 1 ≤ l := by omega
    set TL : ℝ := ((2 : ℝ) ^ l) ^ 2 * 2 ^ L / Real.logb 2 (2 + 2 ^ l * 2 ^ L)
    set Tm : ℝ := ((2 : ℝ) ^ l) ^ 2 * m / Real.logb 2 (2 + 2 ^ l * m)
    have hTm0 : 0 ≤ Tm := by
      have : 0 < Real.logb 2 (2 + (2 : ℝ) ^ l * m) :=
        Real.logb_pos (by norm_num) (by nlinarith only [hd1, hm1])
      positivity
    have hQT : (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) * 2 ^ l ≤ 6 * TL := Level.Q_le_T l L hl1
    have hQ : (1 : ℝ) + (2 : ℝ) ^ Lr + (2 : ℝ) ^ Lc ≤ 6 * TL := by
      have : (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) * 1 ≤ (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) * 2 ^ l := by gcongr
      linarith
    have hGray : (2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ Lc * 2) ≤ 4 * TL :=
      gray_term_le_T_local l L hl1
    have hDecomp : ((selTemp l c m + (selBinCirc D hl c hm xs op).opCount : ℕ) : ℝ) =
        ((Fintype.card (TWRt l L) + cs.opCount : ℕ) : ℝ) + (2 : ℝ) +
          (Fintype.card (SelScratch c L) : ℝ) +
          2 * ((Circ.ofList (wModePrep (R := D ⊕ Fin (concWork l))
            (t_cs := Fintype.card (TWRt l L)) op)).opCount : ℝ) := by
      simp only [selTemp, selBinCirc, wrapSelBin, SelTW, Circ.opCount_map, Circ.opCount_seq,
        Circ.opCount_ofList, List.length_reverse, Fintype.card_sum, Fintype.card_fin, cs]
      push_cast; ring
    have hPrepOp0 :
        ((Circ.ofList (wModePrep (R := D ⊕ Fin (concWork l))
          (t_cs := Fintype.card (TWRt l L)) op)).opCount : ℝ) ≤
        ((2 ^ (Lr + 1) - 1 : ℕ) : ℝ) + ((2 ^ (Lc + 1) - 1 : ℕ) : ℝ) +
        ((2 ^ (c + 1) - 1 + 2 ^ Lr * 2 ^ c : ℕ) : ℝ) +
        (2 * (9 * (((2 ^ Lr * 2 ^ c : ℕ) : ℝ) * ((2 ^ Lc * 2 : ℕ) : ℝ) /
          Real.logb 2 (2 + ((2 ^ Lc * 2 : ℕ) : ℝ)) + ((2 ^ Lc * 2 : ℕ) : ℝ))) +
          ((2 ^ Lc * 2 : ℕ) : ℝ)) := by
      simp only [wModePrep, Circ.opCount_ofList, List.length_append]
      rw [XorLk.length_decoder, XorLk.length_decoder, ← Circ.opCount_ofList, Ext.opCount_gPrep,
        ← Circ.opCount_ofList]
      have hread := Ext.opCount_extRead_le (wModeTable op)
        (wiGW (c := c) (L := L) (R := D ⊕ Fin (concWork l)) (t_cs := Fintype.card (TWRt l L)))
        wiCW wwdW wauxW wmuW
      push_cast at hread ⊢
      linarith
    have hPrepOp :
        ((Circ.ofList (wModePrep (R := D ⊕ Fin (concWork l))
          (t_cs := Fintype.card (TWRt l L)) op)).opCount : ℝ) ≤
        2 * (2 : ℝ) ^ Lr + 2 * 2 ^ Lc + 2 * 2 ^ c + 2 ^ Lr * 2 ^ c +
          36 * (2 : ℝ) ^ c * ((2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ Lc * 2)) +
          38 * (2 : ℝ) ^ Lc := by
      have hsub1 : ((2 ^ (Lr + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ Lr := by
        have : 2 ^ (Lr + 1) - 1 ≤ 2 * 2 ^ Lr := by rw [pow_succ]; omega
        exact_mod_cast this
      have hsub2 : ((2 ^ (Lc + 1) - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ Lc := by
        have : 2 ^ (Lc + 1) - 1 ≤ 2 * 2 ^ Lc := by rw [pow_succ]; omega
        exact_mod_cast this
      have hsub3 : ((2 ^ (c + 1) - 1 + 2 ^ Lr * 2 ^ c : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ c + (2 : ℝ) ^ Lr * 2 ^ c := by
        have : 2 ^ (c + 1) - 1 + 2 ^ Lr * 2 ^ c ≤ 2 * 2 ^ c + 2 ^ Lr * 2 ^ c := by
          rw [pow_succ]; omega
        exact_mod_cast this
      have hMul : ((2 ^ Lr * 2 ^ c : ℕ) : ℝ) * ((2 ^ Lc * 2 : ℕ) : ℝ) =
          2 * (2 : ℝ) ^ c * (2 : ℝ) ^ L := by
        push_cast
        have hsp := Level.two_pow_mul_split L
        calc (2 : ℝ) ^ Lr * 2 ^ c * (2 ^ Lc * 2)
            = 2 * 2 ^ c * ((2 : ℝ) ^ Lr * 2 ^ Lc) := by ring
          _ = 2 * 2 ^ c * 2 ^ L := by rw [hsp]
      have hCast : ((2 ^ Lc * 2 : ℕ) : ℝ) = (2 : ℝ) ^ Lc * 2 := by push_cast; ring
      rw [hMul, hCast] at hPrepOp0
      have hRing : 2 * (9 * (2 * (2 : ℝ) ^ c * (2 : ℝ) ^ L /
          Real.logb 2 (2 + (2 : ℝ) ^ Lc * 2) + (2 : ℝ) ^ Lc * 2)) + (2 : ℝ) ^ Lc * 2 =
          36 * (2 : ℝ) ^ c * ((2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ Lc * 2)) +
          38 * (2 : ℝ) ^ Lc := by ring
      linarith
    have hScratch : (Fintype.card (SelScratch c L) : ℝ) =
        (2 : ℝ) ^ Lr + 2 ^ Lc + 2 ^ c + 2 ^ Lr * 2 ^ c + 2 ^ Lc * 2 + 1 := by
      rw [hCardScr]; push_cast; ring
    have hLin : (2 : ℝ) + (Fintype.card (SelScratch c L) : ℝ) +
        2 * (2 * (2 : ℝ) ^ Lr + 2 * 2 ^ Lc + 2 * 2 ^ c + 2 ^ Lr * 2 ^ c + 38 * 2 ^ Lc) ≤
        83 * (2 : ℝ) ^ c * (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) := by
      rw [hScratch]
      have hmul1 : (2 : ℝ) ^ Lr ≤ (2 : ℝ) ^ Lr * 2 ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      have hmul2 : (2 : ℝ) ^ Lc ≤ (2 : ℝ) ^ Lc * 2 ^ c :=
        le_mul_of_one_le_right (by positivity) h2c
      have h0r : (0 : ℝ) ≤ (2 : ℝ) ^ Lr * 2 ^ c := by positivity
      have h0c : (0 : ℝ) ≤ (2 : ℝ) ^ Lc * 2 ^ c := by positivity
      have hExp : 83 * (2 : ℝ) ^ c * (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) =
          83 * (2 : ℝ) ^ c + 83 * ((2 : ℝ) ^ Lr * 2 ^ c) + 83 * ((2 : ℝ) ^ Lc * 2 ^ c) := by ring
      linarith
    have hcsO : ((Fintype.card (TWRt l L) + cs.opCount : ℕ) : ℝ) ≤ C0 * TL := by
      have hTL0 : 0 ≤ TL := by
        have := Level.logb_pos_two_add l L; positivity
      exact hOcs.trans (mul_le_mul_of_nonneg_right hC0_ge hTL0)
    have hAllL : ((selTemp l c m + (selBinCirc D hl c hm xs op).opCount : ℕ) : ℝ) ≤
        (C0 + 786 * (2 : ℝ) ^ c) * TL := by
      rw [hDecomp]
      have hGray' : 72 * (2 : ℝ) ^ c * ((2 : ℝ) ^ L / Real.logb 2 (2 + (2 : ℝ) ^ Lc * 2)) ≤
          288 * (2 : ℝ) ^ c * TL := by
        have := mul_le_mul_of_nonneg_left hGray (by positivity : (0 : ℝ) ≤ 72 * (2 : ℝ) ^ c)
        linarith
      have hLin' : 83 * (2 : ℝ) ^ c * (1 + (2 : ℝ) ^ Lr + 2 ^ Lc) ≤
          498 * (2 : ℝ) ^ c * TL := by
        have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 83 * (2 : ℝ) ^ c)
        linarith
      linarith only [hcsO, hPrepOp, hLin, hGray', hLin']
    have hTLm : TL ≤ 2 * Tm := T_clog_le_two_T_local l hm
    have hPos : (0 : ℝ) ≤ C0 + 786 * (2 : ℝ) ^ c := by positivity
    calc ((selTemp l c m + (selBinCirc D hl c hm xs op).opCount : ℕ) : ℝ)
        ≤ (C0 + 786 * (2 : ℝ) ^ c) * TL := hAllL
      _ ≤ (C0 + 786 * (2 : ℝ) ^ c) * (2 * Tm) := mul_le_mul_of_nonneg_left hTLm hPos
      _ = (2 * C0 + 1572 * (2 : ℝ) ^ c) * Tm := by ring
      _ ≤ (2 * C0 + 1600 * (2 : ℝ) ^ c) * Tm := by
          apply mul_le_mul_of_nonneg_right _ hTm0
          have : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
          linarith

end SelBinWrapper

end CommonLayout

/-! ### Headline Proposition 3.1(i)-(ii) with common circuit layout parameterized by classical data -/

open CommonLayout

/-- **Proposition 3.1(i)-(ii) with explicit common circuit layout parameterized by classical
program data**:
there exist a common persistent work register `Fin (work |D|)` (`work q ≤ C_w 2^q`), a common
classical program data type `Desc D`, unitary semantics `unit : Desc D → Op (D ⊕ work)`,
a fixed single-program temporary count `progTemp |D|`, a fixed measurement-record weight
vector `γ_prog |D|` (`Weights (γ_prog |D|) 1`), a common single-program circuit family
`progCirc D hD : Desc D → Circ ((D ⊕ work) ⊕ Fin (progTemp |D|))` parameterized solely by
classical program data, a fixed coherent-selection temporary count `selTemp |D| c m`, and
a common `SEL_bin` circuit family parameterized solely by `(xs, op)` on the fixed wire layout
`((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ work))) ⊕ Fin (selTemp |D| c m))`, such that for every
`D` with `|D| ≥ 4095`:

1. **Common single-program layout**: every `ω : Desc D` is implemented by `progCirc D hD ω`
   with the same wire layout and the exact same measurement-record weights `γ_prog |D|`, using
   `O(d)` Toffolis and qubits and `O(d² / log₂(2 + d))` total operations.
2. **(i) Approximation**: every `A : Op D` with `‖A‖ ≤ 2^{-10}` admits `ω : Desc D` with
   `‖Precision.progBlock (unit ω) - A‖ ≤ 2^{-10} / 4`.
3. **(ii) Coherent selection on the common layout**: for every control register width `c`,
   there is `C > 0` such that for every `m ≥ 1`, every list `xs : Fin m → Desc D`, and every
   mode table `op : Fin m → Bits (Fin c) → Mode3`, `selCirc D hD c hm xs op` is elementary on
   the fixed wire set, satisfies `RecordsAre ... (selBinOp (unit ∘ xs) op) (γ_prog |D|)`
   (same record weights independent of `xs` and `op`, exact identity on padded `j ≥ m` and
   unused controls), and achieves `T_of, W ≤ C d √m` and `G ≤ C d² m / log₂(2 + d m)`. -/
def FixedAccuracyCommonLayoutStatement : Prop :=
  ∃ (Cw Cp : ℝ) (work : ℕ → ℕ)
    (Desc : ∀ (D : Type) [Fintype D] [DecidableEq D], Type)
    (unit : ∀ {D : Type} [Fintype D] [DecidableEq D],
      Desc D → Op (D ⊕ Fin (work (Fintype.card D))))
    (pTemp : ℕ → ℕ)
    (γW : ℕ → List ℝ)
    (pCirc : ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      Desc D → Circ ((D ⊕ Fin (work (Fintype.card D))) ⊕ Fin (pTemp (Fintype.card D))))
    (sTemp : ℕ → ℕ → ℕ → ℕ)
    (sCirc : ∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ (c m : ℕ), 0 < m → (Fin m → Desc D) → (Fin m → Bits (Fin c) → Mode3) →
        Circ ((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕
          Fin (sTemp (Fintype.card D) c m))),
    0 < Cw ∧ 0 < Cp ∧
    (∀ q, (work q : ℝ) ≤ Cw * 2 ^ q) ∧
    (∀ q, Weights (γW q) 1) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D] (x : Desc D),
      unit x ∈ Matrix.unitaryGroup (Bits (D ⊕ Fin (work (Fintype.card D)))) ℂ) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D) (x : Desc D),
      (pCirc D hD x).Elem ∧
      RecordsAre (pCirc D hD x)
        (cleanEmb (D ⊕ Fin (work (Fintype.card D))) (Fin (pTemp (Fintype.card D))))
        (cleanEmb (D ⊕ Fin (work (Fintype.card D))) (Fin (pTemp (Fintype.card D))))
        (unit x) (γW (Fintype.card D)) ∧
      ((pCirc D hD x).tofCount : ℝ) ≤ Cp * (2 : ℝ) ^ Fintype.card D ∧
      (Fintype.card ((D ⊕ Fin (work (Fintype.card D))) ⊕ Fin (pTemp (Fintype.card D))) : ℝ) ≤
        Cp * (2 : ℝ) ^ Fintype.card D ∧
      ((pTemp (Fintype.card D) + (pCirc D hD x).opCount : ℕ) : ℝ) ≤
        Cp * (((2 : ℝ) ^ Fintype.card D) ^ 2 / Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D))) ∧
    (∀ (D : Type) [Fintype D] [DecidableEq D], 4095 ≤ Fintype.card D →
      ∀ A : Op D, ‖A‖ ≤ (2⁻¹ : ℝ) ^ 10 →
        ∃ x : Desc D, ‖Precision.progBlock (unit x) - A‖ ≤ (2⁻¹ : ℝ) ^ 10 / 4) ∧
    (∀ c : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (D : Type) [Fintype D] [DecidableEq D] (hD : 4095 ≤ Fintype.card D)
        (m : ℕ) (hm : 0 < m) (xs : Fin m → Desc D) (op : Fin m → Bits (Fin c) → Mode3),
        (sCirc D hD c m hm xs op).Elem ∧
        RecordsAre (sCirc D hD c m hm xs op)
          (cleanEmb (Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D)))))
            (Fin (sTemp (Fintype.card D) c m)))
          (cleanEmb (Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D)))))
            (Fin (sTemp (Fintype.card D) c m)))
          (selBinOp (fun j => unit (xs j)) op) (γW (Fintype.card D)) ∧
        ((sCirc D hD c m hm xs op).tofCount : ℝ) ≤ C * ((2 : ℝ) ^ Fintype.card D * Real.sqrt m) ∧
        (Fintype.card ((Fin c ⊕ (Fin (Nat.clog 2 m) ⊕ (D ⊕ Fin (work (Fintype.card D))))) ⊕
            Fin (sTemp (Fintype.card D) c m)) : ℝ) ≤
          C * ((2 : ℝ) ^ Fintype.card D * Real.sqrt m) ∧
        ((sTemp (Fintype.card D) c m + (sCirc D hD c m hm xs op).opCount : ℕ) : ℝ) ≤
          C * (((2 : ℝ) ^ Fintype.card D) ^ 2 * m /
            Real.logb 2 (2 + (2 : ℝ) ^ Fintype.card D * m)))

/-- **Unconditional proof of Proposition 3.1(i)-(ii) with explicit common circuit layout
parameterized by classical program data**. -/
theorem fixedAccuracyCommonLayoutStatement : FixedAccuracyCommonLayoutStatement := by
  let K := Round.finCoreX Round.walshFam Round.absSupply_walshFam
  obtain ⟨Cp, hCp, hpSpec⟩ := progCirc_spec
  refine ⟨K.C, Cp, Round.concWork,
    fun D _ _ => Round.FDesc (Round.walshFam (Fintype.card D)) (Depth.kk (Fintype.card D) + 1),
    fun x => progUnitX x, progTemp, layoutWeights,
    fun D _ _ hD x => progCirc D hD x, selTemp,
    fun D _ _ hD c _ hm xs op => selBinCirc D hD c hm xs op,
    lt_of_lt_of_le one_pos K.one_le_C, hCp, K.work_le, layoutWeights_valid, fun _ _ _ x => K.unit_mem x,
    hpSpec, fun D _ _ hD A hA => K.exists_desc D hD A hA, selBinCirc_spec⟩

end Graded

