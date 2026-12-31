import GradedSynthesis.Phys.CallCore
import GradedSynthesis.Semantics.SplitLoad

/-!
# The parent bank event of a child call (Sections 6.2 and 6.4)

One bank event of the parent prepares the module phases of all coefficient events of one
selected child alternative:

1. the preparation `pre` of Section 6.4 (copies of the event ports into tile ports, endpoint loads
   from one-hot alternative indicators, scatter into the two banks);
2. teleportation of the two banks, as the live register of a module of width `R q`, through the
   parent's resource `D_{F̂_x}` (selected by the parent label `x`, exact corrections loaded by
   split loads from the one-hot indicators of the two label parts,
   `RecordsAre.teleportSelectedS`);
3. the reversed preparation.

Here the bank data `G u` may depend on the (preserved) label `u`, so `bank_event_dep` generalises
`Bank.BatchW.bank_event` to label-dependent matrices. The result (`bankTele_transfers`): the
output halves of the child's event resources acquire the selected template phase
`selPhase (G u) = Σ_e a_eᵀ F_{u,sel,e} b_e`, with total record weight one.
-/

open Matrix

namespace Graded

namespace Bank.BatchW

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K ng : ℕ}

/-! ### The bank register -/

/-- The two banks as one register of `R q + R q` wires (left bank, then right bank). -/
def bankReg {ι : Type*} (f : BatchW H w M R q h K ng → ι) : Fin (R * q + R * q) → ι :=
  Fin.append (f ∘ bankL) (f ∘ bankR)

lemma bankL_injective : Function.Injective (bankL : Fin (R * q) → BatchW H w M R q h K ng) := by
  intro p p' hp
  simp only [bankL, bL.injEq] at hp
  exact finProdFinEquiv.symm.injective (Prod.ext hp.1 hp.2)

lemma bankR_injective : Function.Injective (bankR : Fin (R * q) → BatchW H w M R q h K ng) := by
  intro p p' hp
  simp only [bankR, bR.injEq] at hp
  exact finProdFinEquiv.symm.injective (Prod.ext hp.1 hp.2)

lemma bankL_ne_bankR (p p' : Fin (R * q)) :
    (bankL p : BatchW H w M R q h K ng) ≠ bankR p' := by
  simp [bankL, bankR]

lemma bankReg_injective {ι : Type*} {f : BatchW H w M R q h K ng → ι}
    (hf : Function.Injective f) : Function.Injective (bankReg f) := by
  intro i j hij
  revert hij
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij <;>
    simp only [bankReg, Fin.append_left, Fin.append_right, Function.comp_apply] at hij
  · rw [bankL_injective (hf hij)]
  · exact absurd (hf hij) (bankL_ne_bankR _ _)
  · exact absurd (hf hij).symm (bankL_ne_bankR _ _)
  · rw [bankR_injective (hf hij)]

lemma bankReg_range {ι : Type*} (f : BatchW H w M R q h K ng → ι) (i : Fin (R * q + R * q)) :
    ∃ b, f b = bankReg f i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact ⟨bankL i, by simp only [bankReg, Fin.append_left, Function.comp_apply]⟩
  · exact ⟨bankR i, by simp only [bankReg, Fin.append_right, Function.comp_apply]⟩

lemma bankReg_castAdd {ι : Type*} (f : BatchW H w M R q h K ng → ι) (z : Bits ι) :
    (z ∘ bankReg f) ∘ Fin.castAdd (R * q) = z ∘ f ∘ bankL := by
  funext i
  simp only [bankReg, Fin.append_left, Function.comp_apply]

lemma bankReg_natAdd {ι : Type*} (f : BatchW H w M R q h K ng → ι) (z : Bits ι) :
    (z ∘ bankReg f) ∘ Fin.natAdd (R * q) = z ∘ f ∘ bankR := by
  funext i
  simp only [bankReg, Fin.append_right, Function.comp_apply]

/-! ### The bank event with label-dependent data -/

/-- **The selected phase of Section 6.4 with label-dependent data.** If the bank data `Fz z` does
not read the gadget wires (it depends on a preserved label), the prepared dense module applies the
selected template phase of the data at that label. -/
theorem bank_event_dep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) {f : BatchW H w M R q h K (ancN rt.k R) → ι} (hf : Function.Injective f)
    (hq : 0 < q) (hm : IsBank m) (hrt : Tests m rt)
    (Fz : Bits ι → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    (hFz : ∀ (z : Bits ι) (u : Bits (BatchW H w M R q h K (ancN rt.k R))),
      Fz (Function.extend f u z) = Fz z)
    {κ : Type*} (E : Matrix (Bits ι) κ ℂ) (hE : ∀ z k, E z k ≠ 0 → Good (z ∘ f)) :
    Circ.listOp ((pre τ m rt).reverse.map (Gate.map f)) *
        mono id (fun z => sgn (Circ.zbil (Fhat τ m (Fz z)) (z ∘ f ∘ bankL) (z ∘ f ∘ bankR))) *
        Circ.listOp ((pre τ m rt).map (Gate.map f)) * E =
      mono id (fun z => sgn (selPhase (Fz z) (z ∘ f))) * E := by
  have hA := Circ.ActsAs.map hf (actsAs_pre τ m rt)
  have hinv : Circ.listOp ((pre τ m rt).map (Gate.map f)).reverse *
      Circ.listOp ((pre τ m rt).map (Gate.map f)) = 1 := by
    rw [← List.map_reverse, Circ.listOp_map hf, Circ.listOp_map hf, ← liftOp_mul hf,
      pre_reverse_mul, liftOp_one hf]
  rw [List.map_reverse, hA.conj_diag hinv _ E hE]
  apply Circ.mono_id_mul_congr E
  intro z k hzk
  obtain ⟨hc, a, ha⟩ := hE z k hzk
  set φ := rtRFn rt (rtLFn rt (Circ.listFn (loads τ m rt) (z ∘ f))) with hφ
  have h1 : Function.extend f φ z ∘ f = φ := Function.extend_comp hf φ z
  have h2 : Function.extend f φ z ∘ f ∘ bankL = φ ∘ bankL := by
    rw [← Function.comp_assoc, h1]
  have h3 : Function.extend f φ z ∘ f ∘ bankR = φ ∘ bankR := by
    rw [← Function.comp_assoc, h1]
  show sgn (Circ.zbil (Fhat τ m (Fz (Function.extend f φ z))) (Function.extend f φ z ∘ f ∘ bankL)
      (Function.extend f φ z ∘ f ∘ bankR)) = sgn (selPhase (Fz z) (z ∘ f))
  rw [hFz, h2, h3, hφ, phase_final τ m rt (Fz z) hm hrt hq hc ha, selPhase_of_oneHot (Fz z) ha]

/-! ### Bank preparation, teleportation through the parent resource, unpreparation -/

/-- The circuit of one parent bank event: preparation, teleportation of the bank register
through the parent resource on `(r, o)` (selected by the label with indicators `e`, load wire
`t`), reversed preparation. -/
noncomputable def bankCirc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) (f : BatchW H w M R q h K (ancN rt.k R) → ι)
    {Lz Lh : ℕ} (r o : Fin (R * q + R * q) → ι) (ez : Bits (Fin Lz) → ι)
    (eh : Bits (Fin Lh) → ι) (s t : ι)
    (G : Bits (Fin (Lz + Lh)) → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) :
    Circ ι :=
  (Circ.ofList ((pre τ m rt).map (Gate.map f))).seq
    ((Circ.teleport (bankReg f) r o
        (Circ.selCorrS ez eh s t o (fun u => Parity.blockQ (Fhat τ m (G u))))).seq
      (Circ.ofList ((pre τ m rt).reverse.map (Gate.map f))))

/-- **One parent bank event.** On inputs carrying the parent's selected module resource on
`(r, o)` next to `Y` (good scratch, one-hot alternative indicators, good label indicators), the
bank event imprints the selected template phase on the event ports, with total weight one. -/
theorem bankTele_transfers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (rt : Router R h) (hrt : Tests m rt)
    (hq : 0 < q) {f : BatchW H w M R q h K (ancN rt.k R) → ι} (hf : Function.Injective f)
    {Lz Lh : ℕ} {r o : Fin (R * q + R * q) → ι} {lab : Fin (Lz + Lh) → ι}
    {ez : Bits (Fin Lz) → ι} {eh : Bits (Fin Lh) → ι} {s t : ι}
    (W : SelTeleWiresS (bankReg f) r o lab ez eh s t)
    (hfr : ∀ b i, f b ≠ r i) (hfo : ∀ b i, f b ≠ o i) (hfl : ∀ b i, f b ≠ lab i)
    (hfz : ∀ b c, f b ≠ ez c) (hfe : ∀ b x, f b ≠ eh x) (hfs : ∀ b, f b ≠ s)
    (hft : ∀ b, f b ≠ t)
    (G : Bits (Fin (Lz + Lh)) → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (Y : Matrix (Bits ι) κ ℂ)
    (hY : ∀ z k, Y z k ≠ 0 →
      (z ∘ r = bzero ∧ z ∘ o = bzero) ∧ GoodSp lab ez eh s t z ∧ Good (z ∘ f)) :
    Transfers (bankCirc τ m rt f r o ez eh s t G)
      (selQ lab o (fun u => Parity.blockQ (Fhat τ m (G u))) *
        Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * Y)
      (mono id (fun z => sgn (selPhase (G (z ∘ lab)) (z ∘ f))) * Y) 1 := by
  unfold bankCirc
  set Q : Bits (Fin (Lz + Lh)) → Matrix (Fin (R * q + R * q)) (Fin (R * q + R * q)) (ZMod 2) :=
    fun u => Parity.blockQ (Fhat τ m (G u)) with hQ
  set gs := (pre τ m rt).map (Gate.map f) with hgs
  have hFr : Circ.Frame gs (fun v => ∃ x, f x = v) := Circ.frame_map_range f _
  have hBr : Circ.Frame (Circ.hReg r ++ Circ.cxReg r o)
      (fun v => (∃ i, r i = v) ∨ ∃ i, o i = v) :=
    Circ.Frame.append ((Parity.frame_hReg r).mono fun _ h => Or.inl h) (Parity.frame_cxReg r o)
  -- commutation with the parent resource
  have hθ : Parity.Indep (fun v => ∃ x, f x = v)
      (fun z : Bits ι => sgn (zquad (Q (z ∘ lab)) (z ∘ o))) := by
    intro z z' hzz
    have e1 : z ∘ lab = z' ∘ lab :=
      funext fun i => hzz (lab i) (by rintro ⟨x, hx⟩; exact hfl x i hx)
    have e2 : z ∘ o = z' ∘ o :=
      funext fun i => hzz (o i) (by rintro ⟨x, hx⟩; exact hfo x i hx)
    simp only [e1, e2]
  have hc1 : Circ.listOp gs * selQ lab o Q = selQ lab o Q * Circ.listOp gs :=
    (Parity.mono_id_comm_listOp hFr hθ).symm
  have hc2 : Circ.listOp gs * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) =
      Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * Circ.listOp gs := by
    apply Parity.listOp_comm_of_disjoint hFr hBr
    rintro v ⟨x, rfl⟩ (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact hfr x i hi.symm
    · exact hfo x i hi.symm
  have T1 : Transfers (Circ.ofList gs)
      (selQ lab o Q * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * Y)
      (selQ lab o Q * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * (Circ.listOp gs * Y)) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc1, Matrix.mul_assoc _ _ (Circ.listOp _),
      hc2]
    simp only [Matrix.mul_assoc]
  -- supports after the preparation
  have hInd : Parity.Indep (fun v => ∃ x, f x = v)
      (fun z : Bits ι => (z ∘ r = bzero ∧ z ∘ o = bzero) ∧ GoodSp lab ez eh s t z) := by
    intro z z' hzz
    have e1 : z ∘ r = z' ∘ r :=
      funext fun i => hzz (r i) (by rintro ⟨x, hx⟩; exact hfr x i hx)
    have e2 : z ∘ o = z' ∘ o :=
      funext fun i => hzz (o i) (by rintro ⟨x, hx⟩; exact hfo x i hx)
    have e3 : z ∘ lab = z' ∘ lab :=
      funext fun i => hzz (lab i) (by rintro ⟨x, hx⟩; exact hfl x i hx)
    have e4 : ∀ a, z (eh a) = z' (eh a) :=
      fun a => hzz (eh a) (by rintro ⟨x, hx⟩; exact hfe x a hx)
    have e5 : z t = z' t := hzz t (by rintro ⟨x, hx⟩; exact hft x hx)
    have e6 : ∀ c, z (ez c) = z' (ez c) :=
      fun c => hzz (ez c) (by rintro ⟨x, hx⟩; exact hfz x c hx)
    have e7 : z s = z' s := hzz s (by rintro ⟨x, hx⟩; exact hfs x hx)
    simp only [GoodSp, GoodLd, e1, e2, e3, e4, e5, e6, e7]
  have hY₁ : ∀ z k, (Circ.listOp gs * Y) z k ≠ 0 →
      (z ∘ r = bzero ∧ z ∘ o = bzero) ∧ GoodSp lab ez eh s t z :=
    Parity.supp_listOp_mul hFr hInd (fun z k h => ⟨(hY z k h).1, (hY z k h).2.1⟩)
  have hE : zeroProj r o * (Circ.listOp gs * Y) = Circ.listOp gs * Y := by
    unfold zeroProj
    apply Parity.mono_id_mul_eq_self
    intro z k hzk
    rw [if_pos (hY₁ z k hzk).1]
  have T2 := (RecordsAre.teleportSelectedS W Q hE (fun z k h => (hY₁ z k h).2)).transfersW
    (teleWeights_weights _)
  -- the reversed preparation
  have hsel : selQ lab (bankReg f) Q =
      mono id (fun z => sgn (Circ.zbil (Fhat τ m ((fun z => G (z ∘ lab)) z))
        (z ∘ f ∘ bankL) (z ∘ f ∘ bankR))) := by
    unfold selQ
    congr 1
    funext z
    rw [hQ]
    dsimp only
    rw [Parity.zquad_blockQ, bankReg_castAdd, bankReg_natAdd]
  have hFz : ∀ (z : Bits ι) (u : Bits (BatchW H w M R q h K (ancN rt.k R))),
      (fun z : Bits ι => G (z ∘ lab)) (Function.extend f u z) = G (z ∘ lab) := by
    intro z u
    dsimp only
    congr 1
    funext i
    exact Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hfl x i hx)
  have T3 : Transfers (Circ.ofList ((pre τ m rt).reverse.map (Gate.map f)))
      (selQ lab (bankReg f) Q * (Circ.listOp gs * Y))
      (mono id (fun z => sgn (selPhase (G (z ∘ lab)) (z ∘ f))) * Y) 1 := by
    apply transfers_ofList
    rw [Matrix.mul_one, hsel, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact bank_event_dep τ m rt hf hq hm hrt (fun z => G (z ∘ lab)) hFz Y
      (fun z k h => (hY z k h).2.2)
  have T := Transfers.seq T1 (Transfers.seq T2 T3)
  simpa only [Matrix.mul_one] using T

end Bank.BatchW

/-! ### Transport of the child's consumption circuit -/

section Consume

variable {P T X : Type*} [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] [Fintype X]
  [DecidableEq X]

/-- Embedding of the consumer's wires `P ⊕ T` into wires with extra temporaries `X`. -/
def consEmb (P T X : Type*) : P ⊕ T → P ⊕ (T ⊕ X) := Sum.map id Sum.inl

omit [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] in
lemma consEmb_injective : Function.Injective (consEmb P T X) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

lemma bemb_consEmb_cleanEmb :
    (bemb (zeroExt (consEmb P T X)) : Matrix _ _ ℂ) * cleanEmb P T = cleanEmb P (T ⊕ X) := by
  rw [cleanEmb_eq, cleanEmb_eq, bemb_mul_bemb]
  congr 1
  funext x
  rw [Function.comp_apply, zeroExt_zeroExt consEmb_injective Sum.inl_injective]
  rfl

/-- **Transport of a consumption circuit** to wires with extra (clean) temporaries: its input is
the transported resource state, written with the transported Bell gates. -/
theorem consume_transfers {Ev : Type*} [Fintype Ev] [DecidableEq Ev] {w : Ev → ℕ}
    (lay : ResLayoutG T Ev w) {Lw : Type*} (lab : Lw → P)
    (F : Bits Lw → ∀ e, Matrix (Fin (w e)) (Fin (w e)) (ZMod 2)) {c : Circ (P ⊕ T)} {V : Op P}
    (hc : Transfers c (lay.resEmb lab F) (cleanEmb P T) V) :
    Transfers (c.map (consEmb P T X))
      (liftOp (consEmb P T X) (lay.selMod lab F) *
        Circ.listOp ((lay.bellGates (P := P)).map (Gate.map (consEmb P T X))) *
          cleanEmb P (T ⊕ X))
      (cleanEmb P (T ⊕ X)) V := by
  have hg := consEmb_injective (P := P) (T := T) (X := X)
  have h := Transfers.map hg hc
  rw [bemb_consEmb_cleanEmb] at h
  refine h.congr_in ?_
  unfold ResLayoutG.resEmb
  rw [Circ.listOp_map hg, ← bemb_consEmb_cleanEmb]
  set S := lay.selMod lab F
  set B := Circ.listOp (lay.bellGates (P := P))
  set g := consEmb P T X
  symm
  calc liftOp g S * liftOp g B * (bemb (zeroExt g) * cleanEmb P T)
      = liftOp g S * (liftOp g B * bemb (zeroExt g)) * cleanEmb P T := by
        simp only [Matrix.mul_assoc]
    _ = liftOp g S * bemb (zeroExt g) * B * cleanEmb P T := by
        rw [liftOp_mul_bemb_zeroExt hg]; simp only [Matrix.mul_assoc]
    _ = bemb (zeroExt g) * (S * B * cleanEmb P T) := by
        rw [liftOp_mul_bemb_zeroExt hg]; simp only [Matrix.mul_assoc]

end Consume

end Graded
