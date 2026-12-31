import GradedSynthesis.Closures.DynamicModel.DynGenClifford
import GradedSynthesis.Closures.DynamicModel.DynGenLower

/-!
# Clifford gates of cost one with general input disposal and output order

The phase transfer adapts the Clifford normalization argument to a single pool of live labels.
At a stop node the ordered output and the final trace are identical on
both sides. The proof does not allocate a new register for either one.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace Graded.GenModel

open Lower

/-- Two record lists agree up to per-record unit global phases. -/
def PhaseRel {α β : Type*} (A B : Matrix α β ℂ) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ A = ω • B

private lemma conjRef_phase_eq {α β : Type*} [Fintype β] (k : ℕ) {ω : ℂ} (hω : ‖ω‖ = 1)
    (M : Matrix α β ℂ) (Y : Matrix (β × Fin k) (β × Fin k) ℂ) :
    conjRef k (ω • M) Y = conjRef k M Y := by
  rw [conjRef_smul]
  have h1 : ω * star ω = 1 := by
    rw [mul_comm]
    exact star_mul_self_of_norm_eq_one hω
  rw [h1, one_smul]

private lemma sum_map_eq_of_forall₂ {α β M : Type*} [AddCommMonoid M]
    {R : α → β → Prop} {f : α → M} {g : β → M}
    (hfg : ∀ a b, R a b → f a = g b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (l₁.map f).sum = (l₂.map g).sum
  | _, _, .nil => rfl
  | _, _, .cons hab hrest => by
    simp only [List.map_cons, List.sum_cons, hfg _ _ hab, sum_map_eq_of_forall₂ hfg hrest]


/-- Dynamic programs admitting all 24 single-qubit Clifford gates at unit gate cost, with
preparation, measurement with feed-forward, 1-operation reset, and free discard/reuse. -/
inductive DynCircGen24 (n : ℕ) : Type where
  | stop (out : Fin n → ℕ) : DynCircGen24 n
  | prep (w : ℕ) (c : DynCircGen24 n) : DynCircGen24 n
  | gate (g : Gate24 ℕ) (c : DynCircGen24 n) : DynCircGen24 n
  | meas (w : ℕ) (c₀ c₁ : DynCircGen24 n) : DynCircGen24 n
  | reset (w : ℕ) (c : DynCircGen24 n) : DynCircGen24 n
  | discard (w : ℕ) (c : DynCircGen24 n) : DynCircGen24 n

namespace DynCircGen24

variable {n : ℕ}

/-- Place a `Gate24` on the live wires `Wr L` if all its wires are live. -/
def gateLive24 (L : Finset ℕ) : Gate24 ℕ → Option (Gate24 (DynCircGen.Wr L))
  | .base g => (DynCircGen.gateLiveG L g).map .base
  | .cliff1 w U hU => (DynCircGen.liveG L w).map fun u => .cliff1 u U hU

/-- Kraus operators of a dynamic full-Clifford program. -/
noncomputable def kraus : (L : Finset ℕ) → DynCircGen24 n →
    List (Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ)
  | L, stop out => (Finset.univ : Finset (Bits (DynCircGen.Wr (DynCircGen.restG L out)))).toList.map
      (DynCircGen.outG L out)
  | L, prep w c => (kraus (insert w L) c).map (· * bemb (DynCircGen.prepBitsG L w))
  | L, gate g c => match gateLive24 L g with
    | some g' => (kraus L c).map (· * g'.op)
    | none => []
  | L, meas w c₀ c₁ => match DynCircGen.liveG L w with
    | some u =>
      (kraus L c₀).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c₁).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ =>
          K * Circ.proj u true)
    | none => []
  | L, reset w c => match DynCircGen.liveG L w with
    | some u =>
      (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ =>
          K * Circ.proj u false) ++
        (kraus L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ =>
          K * ((Gate.x u).op * Circ.proj u true))
    | none => []
  | L, discard w c => (kraus (L.erase w) c).map (· * (bemb (DynCircGen.discBitsG L w false))ᴴ) ++
      (kraus (L.erase w) c).map (· * (bemb (DynCircGen.discBitsG L w true))ᴴ)

/-- Live-wire discipline for `DynCircGen24`. -/
def WF : Finset ℕ → DynCircGen24 n → Prop
  | L, stop out => Function.Injective out ∧ ∀ i, out i ∈ L
  | L, prep w c => w ∉ L ∧ WF (insert w L) c
  | L, gate g c => (gateLive24 L g).isSome ∧ WF L c
  | L, meas w c₀ c₁ => (DynCircGen.liveG L w).isSome ∧ WF L c₀ ∧ WF L c₁
  | L, reset w c => (DynCircGen.liveG L w).isSome ∧ WF L c
  | L, discard w c => w ∈ L ∧ WF (L.erase w) c

/-- Elementary predicate (full 24-Clifford + distinct-wire `CNOT` + distinct-wire `Toffoli`). -/
def Elem : DynCircGen24 n → Prop
  | stop _ => True
  | prep _ c => Elem c
  | gate g c => g.Elem ∧ Elem c
  | meas _ c₀ c₁ => Elem c₀ ∧ Elem c₁
  | reset _ c => Elem c
  | discard _ c => Elem c

/-- Clifford+`T` predicate (full 24-Clifford, no Toffoli). -/
def NoToffoli : DynCircGen24 n → Prop
  | stop _ => True
  | prep _ c => NoToffoli c
  | gate g c => g.isToffoli = false ∧ NoToffoli c
  | meas _ c₀ c₁ => NoToffoli c₀ ∧ NoToffoli c₁
  | reset _ c => NoToffoli c
  | discard _ c => NoToffoli c

def tofCount : DynCircGen24 n → ℕ
  | stop _ => 0
  | prep _ c => tofCount c
  | gate g c => g.tof + tofCount c
  | meas _ c₀ c₁ => max (tofCount c₀) (tofCount c₁)
  | reset _ c => tofCount c
  | discard _ c => tofCount c

def tcount : DynCircGen24 n → ℕ
  | stop _ => 0
  | prep _ c => tcount c
  | gate g c => g.cost + tcount c
  | meas _ c₀ c₁ => max (tcount c₀) (tcount c₁)
  | reset _ c => tcount c
  | discard _ c => tcount c

def opCount : DynCircGen24 n → ℕ
  | stop _ => 0
  | prep _ c => 1 + opCount c
  | gate _ c => 1 + opCount c
  | meas _ c₀ c₁ => 1 + max (opCount c₀) (opCount c₁)
  | reset _ c => 1 + opCount c
  | discard _ c => opCount c

def peakG : Finset ℕ → DynCircGen24 n → ℕ
  | L, stop _ => L.card
  | L, prep w c => max L.card (peakG (insert w L) c)
  | L, gate _ c => max L.card (peakG L c)
  | L, meas _ c₀ c₁ => max L.card (max (peakG L c₀) (peakG L c₁))
  | L, reset _ c => max L.card (peakG L c)
  | L, discard w c => max L.card (peakG (L.erase w) c)

/-- Prepend a list of primitive gates to a `DynCircGen n`. -/
def prependGates : List (Gate ℕ) → DynCircGen n → DynCircGen n
  | [], c => c
  | g :: gs, c => .gate g (prependGates gs c)

/-- Compile a `DynCircGen24 n` into a primitive `DynCircGen n`. -/
noncomputable def toGen : DynCircGen24 n → DynCircGen n
  | stop out => .stop out
  | prep w c => .prep w c.toGen
  | gate g c => prependGates g.compile c.toGen
  | meas w c₀ c₁ => .meas w c₀.toGen c₁.toGen
  | reset w c => .reset w c.toGen
  | discard w c => .discard w c.toGen

private lemma wf_prependGates {L : Finset ℕ} {gs : List (Gate ℕ)} {c : DynCircGen n}
    (hgs : ∀ g ∈ gs, (DynCircGen.gateLiveG L g).isSome) (hc : DynCircGen.WFG L c) :
    DynCircGen.WFG L (prependGates gs c) := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma elem_prependGates {gs : List (Gate ℕ)} {c : DynCircGen n}
    (hgs : ∀ g ∈ gs, g.Elem) (hc : c.Elem) : (prependGates gs c).Elem := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma noToffoli_prependGates {gs : List (Gate ℕ)} {c : DynCircGen n}
    (hgs : ∀ g ∈ gs, g.isToffoli = false) (hc : c.NoToffoli) :
    (prependGates gs c).NoToffoli := by
  induction gs with
  | nil => exact hc
  | cons g gs ih =>
    exact ⟨hgs g List.mem_cons_self, ih fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')⟩

private lemma tofCount_prependGates (gs : List (Gate ℕ)) (c : DynCircGen n) :
    (prependGates gs c).tofCount = (gs.map Gate.tof).sum + c.tofCount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCircGen.tofCount, ih, Nat.add_assoc]

private lemma tcount_prependGates (gs : List (Gate ℕ)) (c : DynCircGen n) :
    (prependGates gs c).tcount = (gs.map Gate.cost).sum + c.tcount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCircGen.tcount, ih, Nat.add_assoc]

private lemma opCount_prependGates (gs : List (Gate ℕ)) (c : DynCircGen n) :
    (prependGates gs c).opCount = gs.length + c.opCount := by
  induction gs with
  | nil => simp [prependGates]
  | cons g gs ih => simp [prependGates, DynCircGen.opCount, ih]; omega

private lemma peakG_prependGates (L : Finset ℕ) (gs : List (Gate ℕ)) (c : DynCircGen n) :
    DynCircGen.peakG L (prependGates gs c) = DynCircGen.peakG L c := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [prependGates, DynCircGen.peakG, ih]
    exact max_eq_right (card_le_peakG L c)

private lemma gateLive_toGate {L : Finset ℕ} {w : ℕ} {u : DynCircGen.Wr L}
    (hw : DynCircGen.liveG L w = some u) (g : CliffGen) :
    DynCircGen.gateLiveG L (g.toGate w) = some (g.toGate u) := by
  cases g <;> simp [CliffGen.toGate, DynCircGen.gateLiveG, hw]

private lemma kraus_prependGates_toGate {L : Finset ℕ} {w : ℕ} {u : DynCircGen.Wr L}
    (hw : DynCircGen.liveG L w = some u) (gs : List CliffGen) (c : DynCircGen n) :
    DynCircGen.krausG L (prependGates (gs.map (CliffGen.toGate w)) c) =
      (DynCircGen.krausG L c).map (fun K : Matrix (Bits (Fin n)) (Bits (DynCircGen.Wr L)) ℂ =>
        K * opsProd (gs.map (CliffGen.toGate u))) := by
  induction gs with
  | nil => simp [prependGates, opsProd]
  | cons g gs ih =>
    simp only [List.map_cons, prependGates, DynCircGen.krausG, gateLive_toGate hw g, ih,
      opsProd, List.map_map]
    refine List.map_congr_left fun K _ => ?_
    simp only [Function.comp_apply, Matrix.mul_assoc]

lemma toGen_wf (c : DynCircGen24 n) : ∀ L : Finset ℕ, WF L c → DynCircGen.WFG L c.toGen := by
  induction c with
  | stop _ => intro L h; exact h
  | prep w c ih => intro L h; exact ⟨h.1, ih _ h.2⟩
  | gate g c ih =>
    intro L h
    refine wf_prependGates ?_ (ih L h.2)
    cases g with
    | base g =>
      intro g' hg'
      simp only [Gate24.compile, List.mem_singleton] at hg'
      subst hg'
      simpa [gateLive24] using h.1
    | cliff1 w U hU =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨u, hu, -⟩ := hg'
      intro g0 hg0
      simp only [Gate24.compile, List.mem_map] at hg0
      obtain ⟨cg, -, rfl⟩ := hg0
      simp [gateLive_toGate hu cg]
  | meas w c₀ c₁ ih₀ ih₁ => intro L h; exact ⟨h.1, ih₀ L h.2.1, ih₁ L h.2.2⟩
  | reset w c ih => intro L h; exact ⟨h.1, ih L h.2⟩
  | discard w c ih => intro L h; exact ⟨h.1, ih _ h.2⟩

lemma toGen_elem {c : DynCircGen24 n} (hc : c.Elem) : c.toGen.Elem := by
  induction c with
  | stop _ => trivial
  | prep _ c ih => exact ih hc
  | gate g c ih => exact elem_prependGates (Gate24.compile_elem hc.1) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  | reset _ c ih => exact ih hc
  | discard _ c ih => exact ih hc

lemma toGen_noToffoli {c : DynCircGen24 n} (hc : c.NoToffoli) : c.toGen.NoToffoli := by
  induction c with
  | stop _ => trivial
  | prep _ c ih => exact ih hc
  | gate g c ih => exact noToffoli_prependGates (Gate24.compile_isToffoli hc.1) (ih hc.2)
  | meas _ c₀ c₁ ih₀ ih₁ => exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  | reset _ c ih => exact ih hc
  | discard _ c ih => exact ih hc

lemma toGen_tofCount (c : DynCircGen24 n) : c.toGen.tofCount = c.tofCount := by
  induction c with
  | stop _ => rfl
  | prep _ c ih => exact ih
  | gate g c ih => rw [toGen, tofCount_prependGates, Gate24.compile_tof, ih, tofCount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [toGen, DynCircGen.tofCount, tofCount, ih₀, ih₁]
  | reset _ c ih => exact ih
  | discard _ c ih => exact ih

lemma toGen_tcount (c : DynCircGen24 n) : c.toGen.tcount = c.tcount := by
  induction c with
  | stop _ => rfl
  | prep _ c ih => exact ih
  | gate g c ih => rw [toGen, tcount_prependGates, Gate24.compile_cost, ih, tcount]
  | meas _ c₀ c₁ ih₀ ih₁ => simp [toGen, DynCircGen.tcount, tcount, ih₀, ih₁]
  | reset _ c ih => exact ih
  | discard _ c ih => exact ih

lemma toGen_opCount_le (c : DynCircGen24 n) : c.toGen.opCount ≤ 5 * c.opCount := by
  induction c with
  | stop _ => simp [toGen, DynCircGen.opCount, opCount]
  | prep _ c ih => simp only [toGen, DynCircGen.opCount, opCount]; omega
  | gate g c ih =>
    have hlen := g.compile_length_le
    rw [toGen, opCount_prependGates, opCount]
    omega
  | meas _ c₀ c₁ ih₀ ih₁ => simp only [toGen, DynCircGen.opCount, opCount]; omega
  | reset _ c ih => simp only [toGen, DynCircGen.opCount, opCount]; omega
  | discard _ c ih => exact ih

lemma toGen_peakG (c : DynCircGen24 n) : ∀ L : Finset ℕ,
    DynCircGen.peakG L c.toGen = peakG L c := by
  induction c with
  | stop _ => intro L; rfl
  | prep w c ih => intro L; simp [toGen, DynCircGen.peakG, peakG, ih]
  | gate g c ih =>
    intro L
    rw [toGen, peakG_prependGates, ih, peakG]
    have hcard : L.card ≤ peakG L c := by
      rw [← ih L]; exact card_le_peakG L c.toGen
    exact (max_eq_right hcard).symm
  | meas w c₀ c₁ ih₀ ih₁ => intro L; simp [toGen, DynCircGen.peakG, peakG, ih₀, ih₁]
  | reset w c ih => intro L; simp [toGen, DynCircGen.peakG, peakG, ih]
  | discard w c ih => intro L; simp [toGen, DynCircGen.peakG, peakG, ih]

private lemma forall₂_map_k {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    (f : α → γ) (g : β → δ) {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hfg : ∀ a b, R a b → S (f a) (g b)) :
    List.Forall₂ S (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hfg _ _ hab) ih

private lemma forall₂_append_k {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (h' : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab ih

lemma toGen_kraus_phase (c : DynCircGen24 n) : ∀ L : Finset ℕ, WF L c →
    List.Forall₂ PhaseRel (kraus L c) (DynCircGen.krausG L c.toGen) := by
  induction c with
  | stop _ =>
    intro L _
    simp only [kraus, toGen, DynCircGen.krausG]
    exact forall₂_map_k _ _ (List.forall₂_iff_get.2 ⟨rfl, fun _ _ _ => rfl⟩)
      fun _ _ h => ⟨1, norm_one, by rw [h, one_smul]⟩
  | prep w c ih =>
    intro L h
    simp only [kraus, toGen, DynCircGen.krausG]
    refine forall₂_map_k _ _ (ih _ h.2) ?_
    rintro K K' ⟨ω, hω, rfl⟩
    exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | gate g c ih =>
    intro L h
    cases g with
    | base g =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨g₀, hg₀, rfl⟩ := hg'
      simp only [kraus, gateLive24, hg₀, Option.map_some, Gate24.op, toGen, Gate24.compile,
        prependGates, DynCircGen.krausG]
      refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩
      exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    | cliff1 w U hU =>
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 h.1
      simp only [gateLive24, Option.map_eq_some_iff] at hg'
      obtain ⟨u, hu, rfl⟩ := hg'
      obtain ⟨ω₀, -, hω₀, hUeq⟩ := Gate24.decomp1Q_spec hU
      have hop : oneQ u U = ω₀ • opsProd ((Gate24.decomp1Q hU).map (CliffGen.toGate u)) := by
        calc oneQ u U = oneQ u (ω₀ • list1Q (Gate24.decomp1Q hU)) := congrArg (oneQ u) hUeq
          _ = ω₀ • oneQ u (list1Q (Gate24.decomp1Q hU)) := oneQ_smul u ω₀ _
          _ = ω₀ • opsProd ((Gate24.decomp1Q hU).map (CliffGen.toGate u)) := by
            rw [listOp_toGate]
      simp only [kraus, gateLive24, hu, Option.map_some, Gate24.op, toGen, Gate24.compile]
      rw [kraus_prependGates_toGate hu]
      refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩
      refine ⟨ω * ω₀, by rw [norm_mul, hω, hω₀, mul_one], ?_⟩
      rw [hop, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | meas w c₀ c₁ ih₀ ih₁ =>
    intro L h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h.1
    simp only [kraus, toGen, DynCircGen.krausG, hu]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih₀ L h.2.1) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih₁ L h.2.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | reset w c ih =>
    intro L h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h.1
    simp only [kraus, toGen, DynCircGen.krausG, hu]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih L h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
  | discard w c ih =>
    intro L h
    simp only [kraus, toGen, DynCircGen.krausG]
    refine forall₂_append_k ?_ ?_
    · refine forall₂_map_k _ _ (ih _ h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩
    · refine forall₂_map_k _ _ (ih _ h.2) ?_
      rintro K K' ⟨ω, hω, rfl⟩; exact ⟨ω, hω, Matrix.smul_mul _ _ _⟩

end DynCircGen24

/-- Dynamic circuit of the paper model admitting all 24 single-qubit Clifford gates at unit cost. -/
structure PaperCircuitGen24 (N : ℕ) where
  n : ℕ
  prog : DynCircGen24 n
  dim_le : N ≤ 2 ^ n

namespace PaperCircuitGen24

variable {N : ℕ} (p : PaperCircuitGen24 N)

def WF : Prop := DynCircGen24.WF (Finset.range p.n) p.prog

def Elem : Prop := p.prog.Elem

def NoToffoli : Prop := p.prog.NoToffoli

def tofCount : ℕ := p.prog.tofCount

def tcount : ℕ := p.prog.tcount

def gateCount : ℕ := (p.n - Nat.clog 2 N) + p.prog.opCount

def peakWidth : ℕ := DynCircGen24.peakG (Finset.range p.n) p.prog

noncomputable def inEmb : Matrix (Bits (DynCircGen.Wr (Finset.range p.n))) (Fin N) ℂ :=
  bemb fun j : Fin N => fun w : DynCircGen.Wr (Finset.range p.n) => Nat.testBit j w.1

noncomputable def kraus : List (Matrix (Bits (Fin p.n)) (Fin N) ℂ) :=
  (DynCircGen24.kraus (Finset.range p.n) p.prog).map (· * p.inEmb)

def Approximates (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ), TraceNormLE X 1 →
    TraceNormLE ((p.kraus.map fun K => (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        (K ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ).sum -
      ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * X *
        ((bemb (fun i : Fin N => binEnc p.n i) * U) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ) ε

/-- Compile into a primitive `PaperCircuitGen N` preserving `peakWidth`, `tofCount`, `tcount`, and
the data-output quantum channel exactly. -/
noncomputable abbrev toGen : PaperCircuitGen N where
  n := p.n
  prog := p.prog.toGen
  dim_le := p.dim_le

theorem toGen_wf (hp : p.WF) : p.toGen.WF := DynCircGen24.toGen_wf p.prog (Finset.range p.n) hp

theorem toGen_elem (he : p.Elem) : p.toGen.Elem := DynCircGen24.toGen_elem he

theorem toGen_noToffoli (hnt : p.NoToffoli) : p.toGen.NoToffoli :=
  DynCircGen24.toGen_noToffoli hnt

theorem toGen_tofCount : p.toGen.tofCount = p.tofCount := DynCircGen24.toGen_tofCount p.prog

theorem toGen_tcount : p.toGen.tcount = p.tcount := DynCircGen24.toGen_tcount p.prog

theorem toGen_peakWidth : p.toGen.peakWidth = p.peakWidth := by
  simp [toGen, PaperCircuitGen.peakWidth, peakWidth, DynCircGen24.toGen_peakG]

theorem toGen_gateCount_le : p.toGen.gateCount ≤ 5 * p.gateCount := by
  have h := DynCircGen24.toGen_opCount_le p.prog
  simp only [toGen, PaperCircuitGen.gateCount, gateCount]
  omega

theorem toGen_approximates_iff (hp : p.WF) (U : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    p.toGen.Approximates U ε ↔ p.Approximates U ε := by
  have hch : ∀ (k : ℕ) (X : Matrix (Fin N × Fin k) (Fin N × Fin k) ℂ),
      (p.kraus.map fun K => conjRef k K X).sum =
        (p.toGen.kraus.map fun K => conjRef k K X).sum := by
    intro k X
    rw [kraus, PaperCircuitGen.kraus, List.map_map, List.map_map]
    refine sum_map_eq_of_forall₂ ?_ (DynCircGen24.toGen_kraus_phase p.prog (Finset.range p.n) hp)
    rintro K K' ⟨ω, hω, rfl⟩
    show conjRef k ((ω • K') * p.inEmb) X = conjRef k (K' * p.toGen.inEmb) X
    rw [Matrix.smul_mul, conjRef_phase_eq k hω]
    rfl
  constructor <;> intro h k X hX
  · have h1 := h k X hX
    change TraceNormLE ((p.toGen.kraus.map fun K => conjRef k K X).sum - _) ε at h1
    change TraceNormLE ((p.kraus.map fun K => conjRef k K X).sum - _) ε
    rw [hch k X]
    exact h1
  · have h1 := h k X hX
    change TraceNormLE ((p.kraus.map fun K => conjRef k K X).sum - _) ε at h1
    change TraceNormLE ((p.toGen.kraus.map fun K => conjRef k K X).sum - _) ε
    rw [← hch k X]
    exact h1


/-- The complete reduction. Primitive Clifford expansion and final output routing
use only live positions, including positions freed by discarding the input. -/
theorem compile_spec (hp : p.WF) :
    (p.Elem → p.toGen.compile.circ.Elem) ∧
    (p.NoToffoli → p.toGen.compile.circ.NoToffoli) ∧
    (∀ U ε, p.toGen.compile.Approximates U ε ↔ p.Approximates U ε) ∧
    p.toGen.compile.tofCount = p.tofCount ∧ p.toGen.compile.circ.tcount = p.tcount ∧
    p.toGen.compile.width = p.peakWidth ∧
    p.toGen.compile.gateCount ≤ 20 * p.gateCount + 5 * p.n := by
  obtain ⟨he, ht, ha, hto, htc, hw, hg⟩ := GenModel.compile_spec p.toGen (p.toGen_wf hp)
  refine ⟨fun h => he (p.toGen_elem h), fun h => ht (p.toGen_noToffoli h),
    fun U ε => (ha U ε).trans (p.toGen_approximates_iff hp U ε),
    hto.trans p.toGen_tofCount, htc.trans p.toGen_tcount, hw.trans p.toGen_peakWidth, ?_⟩
  have hn : p.toGen.n = p.n := rfl
  have := p.toGen_gateCount_le
  omega

end PaperCircuitGen24

/-- **Proposition 10.4 in the general dynamic model** (`PaperCircuitGen24`, `peakWidth`): Toffoli
count, operation count, `W² + W T` and the pure product `W T`, each conclusion from its own
uniform bounds. -/
def LowerStatementGenModel24 : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tofCount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
          ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧ c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb)

/-- **Proposition 10.4 (Clifford+`T` circuits) in the general dynamic model**, with the non-Clifford count. -/
def LowerStatementGenModel24CliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Gb Wb : ℝ,
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).tcount : ℝ) ≤ Tb) →
        c * (N * Real.sqrt (ell ε) + ell ε) ≤ Tb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ((F U).gateCount : ℝ) ≤ Gb) →
        c * ((N : ℝ) ^ 2 * ell ε / Real.logb 2 (2 + N * ell ε) + ell ε) ≤ Gb) ∧
      ((∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
          ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
        c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb ^ 2 + Wb * Tb ∧ c * ((N : ℝ) ^ 2 * ell ε) ≤ Wb * Tb)

/-- **Optimal-Toffoli width lower bound in the general dynamic model.** -/
def LowerWidthStatementGenModel24 : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, (F U).WF ∧ (F U).Elem ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tofCount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

/-- **Optimal-non-Clifford-count width lower bound for Clifford+`T` programs in the general
dynamic model.** -/
def LowerWidthStatementGenModel24CliffordT : Prop :=
  ∃ c L₀ : ℝ, 0 < c ∧ ∀ K : ℝ, 0 ≤ K → ∀ N : ℕ, 2 ≤ N → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    L₀ ≤ (N : ℝ) ^ 2 * ell ε →
    ∀ F : Matrix (Fin N) (Fin N) ℂ → PaperCircuitGen24 N,
      (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        (F U).WF ∧ (F U).NoToffoli ∧ (F U).Approximates U ε) →
      ∀ Tb Wb : ℝ, (∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ((F U).tcount : ℝ) ≤ Tb ∧ ((F U).peakWidth : ℝ) ≤ Wb) →
      Tb ≤ K * (N * Real.sqrt (ell ε) + ell ε) →
      min 1 (c / (1 + 2 * K)) * min (N * Real.sqrt (ell ε)) ((N : ℝ) ^ 2) ≤ Wb

theorem lowerStatementGenModel24 : LowerStatementGenModel24 := by
  obtain ⟨c, L, hc, h⟩ := lowerStatementGenModel
  refine ⟨c / 5, L, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb
  obtain ⟨hT, hG, hW⟩ := h N hN ε hε0 hε1 hL (fun U => (F U).toGen)
    (fun U hU => ⟨(F U).toGen_wf (hF U hU).1, (F U).toGen_elem (hF U hU).2.1,
      ((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩) Tb (5 * Gb) Wb
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_⟩
  · have h' := hT fun U hU => by rw [PaperCircuitGen24.toGen_tofCount]; exact hB U hU
    have h0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 h1)
    linarith
  · have h' := hG fun U hU => by
      have hle : ((F U).toGen.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).toGen_gateCount_le
      exact hle.trans (mul_le_mul_of_nonneg_left (hB U hU) (by norm_num))
    linarith
  · obtain ⟨ha, hb⟩ := hW fun U hU => by
      rw [PaperCircuitGen24.toGen_tofCount, PaperCircuitGen24.toGen_peakWidth]
      exact hB U hU
    have ht : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 h1).1
    have hw : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 h1).2
    have hp := mul_nonneg hw ht
    constructor <;> linarith [sq_nonneg Wb]

theorem lowerWidthStatementGenModel24 : LowerWidthStatementGenModel24 := by
  obtain ⟨c, L, hc, h⟩ := lowerWidthStatementGenModel
  refine ⟨c, L, hc, ?_⟩
  intro K hK N hN ε hε0 hε1 hL F hF Tb Wb hB hTb
  refine h K hK N hN ε hε0 hε1 hL (fun U => (F U).toGen)
    (fun U hU => ⟨(F U).toGen_wf (hF U hU).1, (F U).toGen_elem (hF U hU).2.1,
      ((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩) Tb Wb ?_ hTb
  intro U hU
  rw [PaperCircuitGen24.toGen_tofCount, PaperCircuitGen24.toGen_peakWidth]
  exact hB U hU

theorem lowerStatementGenModel24CliffordT : LowerStatementGenModel24CliffordT := by
  obtain ⟨c, L, hc, h⟩ := lowerStatementGenModelCliffordT
  refine ⟨c / 5, L, by positivity, ?_⟩
  intro N hN ε hε0 hε1 hL F hF Tb Gb Wb
  obtain ⟨hT, hG, hW⟩ := h N hN ε hε0 hε1 hL (fun U => (F U).toGen)
    (fun U hU => ⟨(F U).toGen_wf (hF U hU).1, (F U).toGen_noToffoli (hF U hU).2.1,
      ((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩) Tb (5 * Gb) Wb
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := one_mem _
  refine ⟨fun hB => ?_, fun hB => ?_, fun hB => ?_⟩
  · have h' := hT fun U hU => by rw [PaperCircuitGen24.toGen_tcount]; exact hB U hU
    have h0 : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 h1)
    linarith
  · have h' := hG fun U hU => by
      have hle : ((F U).toGen.gateCount : ℝ) ≤ 5 * (F U).gateCount := by
        exact_mod_cast (F U).toGen_gateCount_le
      exact hle.trans (mul_le_mul_of_nonneg_left (hB U hU) (by norm_num))
    linarith
  · obtain ⟨ha, hb⟩ := hW fun U hU => by
      rw [PaperCircuitGen24.toGen_tcount, PaperCircuitGen24.toGen_peakWidth]
      exact hB U hU
    have ht : 0 ≤ Tb := (Nat.cast_nonneg _).trans (hB 1 h1).1
    have hw : 0 ≤ Wb := (Nat.cast_nonneg _).trans (hB 1 h1).2
    have hp := mul_nonneg hw ht
    constructor <;> linarith [sq_nonneg Wb]

theorem lowerWidthStatementGenModel24CliffordT : LowerWidthStatementGenModel24CliffordT := by
  obtain ⟨c, L, hc, h⟩ := lowerWidthStatementGenModelCliffordT
  refine ⟨c, L, hc, ?_⟩
  intro K hK N hN ε hε0 hε1 hL F hF Tb Wb hB hTb
  refine h K hK N hN ε hε0 hε1 hL (fun U => (F U).toGen)
    (fun U hU => ⟨(F U).toGen_wf (hF U hU).1, (F U).toGen_noToffoli (hF U hU).2.1,
      ((F U).toGen_approximates_iff (hF U hU).1 U ε).2 (hF U hU).2.2⟩) Tb Wb ?_ hTb
  intro U hU
  rw [PaperCircuitGen24.toGen_tcount, PaperCircuitGen24.toGen_peakWidth]
  exact hB U hU

end Graded.GenModel
