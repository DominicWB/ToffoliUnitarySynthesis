import GradedSynthesis.Micro.Dec
import GradedSynthesis.Micro.Flag

/-!
# The exact microleaf interpreter (Section 4, "Realising the rounded matrix exactly")

One fixed gate list `ipL` on the wires `IWm = programme ⊕ ((address ⊕ flag) ⊕ data) ⊕ scratch`:

1. Hadamards on the `m` address wires;
2. `decC`: the decoder program (`Micro/Dec.lean`) XORs the found flag, the coordinate index bits
   and the sign of the lookup state `decL p a` into its output wires (compute, copy, uncompute);
3. `dataOp`: the flag is XOR-ed with `fd ∧ [x = k]` (`Micro/Flag.lean`) and flipped, then
   `x ⊕= k`, `x ⊕= i`, `S` on the part bit and `Z` on the sign;
4. `decC` again (the outputs are erased), and the Hadamards.

On a clean scratch the interpreter acts on `(address ⊕ flag) ⊕ data` as
`csemL p = H · Σ_a |a⟩⟨a| ⊗ MsL (decL p a) · H` (`listOp_ipL_E0`), the leaf operator of Section 4
with the lookup state decoded from the programme; for the unary encoding of integer coefficients
this is exactly `Prog.leafU` (`csemL_encL`). For every scratch value the interpreter preserves
the programme register and the scratch (`listOp_ipL_apply`: it is block diagonal in them), so it
can be run coherently on a loaded programme, with control and as its exact adjoint.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace Micro

open SLP

variable (bexp m K : ℕ)

/-- Number of decoder ancillas. -/
abbrev nD : ℕ := (decGates bexp m K).length

/-- Number of flag-test ancillas. -/
abbrev nF : ℕ := (flagGates bexp).length

/-- Scratch: decoder ancillas, decoder outputs, flag-test ancillas. -/
abbrev ScrM := Fin (nD bexp m K) ⊕ (DecO bexp ⊕ Fin (nF bexp))

/-- The persistent leaf wires: (address ⊕ flag) ⊕ data. -/
abbrev QL := Prog.LW m ⊕ Fin bexp

/-- The interpreter wires: programme ⊕ (leaf wires ⊕ scratch). -/
abbrev IWm := Fin K ⊕ (QL bexp m ⊕ ScrM bexp m K)

variable {bexp m K}

/-! ### States and wires -/

/-- A state: programme, leaf wires, scratch. -/
def asm (p : Bits (Fin K)) (q : Bits (QL bexp m)) (s : Bits (ScrM bexp m K)) :
    Bits (IWm bexp m K) :=
  Sum.elim p (Sum.elim q s)

/-- A scratch value: decoder ancillas, decoder outputs, flag-test ancillas. -/
def scr (d : Bits (Fin (nD bexp m K))) (y : Bits (DecO bexp)) (f : Bits (Fin (nF bexp))) :
    Bits (ScrM bexp m K) :=
  Sum.elim d (Sum.elim y f)

/-- The clean scratch with decoder outputs `y`. -/
def scrY (y : Bits (DecO bexp)) : Bits (ScrM bexp m K) := scr (fun _ => false) y fun _ => false

lemma scrY_zero : (scrY (fun _ => false) : Bits (ScrM bexp m K)) = fun _ => false := by
  funext v; rcases v with d | y | f <;> rfl

def qW (q : QL bexp m) : IWm bexp m K := .inr (.inl q)
def progW (j : Fin K) : IWm bexp m K := .inl j
def addrW (i : Fin m) : IWm bexp m K := qW (.inl (.inl i))
def flagW : IWm bexp m K := qW (.inl (.inr ()))
def dataW (b : Fin bexp) : IWm bexp m K := qW (.inr b)
def dAncW (j : Fin (nD bexp m K)) : IWm bexp m K := .inr (.inr (.inl j))
def dOutW (o : DecO bexp) : IWm bexp m K := .inr (.inr (.inr (.inl o)))
def fAncW (j : Fin (nF bexp)) : IWm bexp m K := .inr (.inr (.inr (.inr j)))

/-- The found-flag output. -/
def fdO : DecO bexp := .inl ()
/-- Coordinate index output bit `i`. -/
def obO (i : ℕ) (h : i < Prog.k2 bexp) : DecO bexp := .inr (.inl ⟨i, h⟩)
/-- The sign output. -/
def osO : DecO bexp := .inr (.inr ())

/-- The column bits `k` (index bits `bexp, …, 2 bexp - 1`). -/
def kW (b : Fin bexp) : IWm bexp m K :=
  dOutW (obO (bexp + b) (by have := b.isLt; simp only [Prog.k2]; omega))
/-- The row bits `i` (index bits `0, …, bexp - 1`). -/
def iW (b : Fin bexp) : IWm bexp m K :=
  dOutW (obO b (by have := b.isLt; simp only [Prog.k2]; omega))
/-- The part bit (index bit `2 bexp`). -/
def partW : IWm bexp m K := dOutW (obO (2 * bexp) (by simp only [Prog.k2]; omega))
/-- The sign output wire. -/
def osW : IWm bexp m K := dOutW osO

lemma qW_injective : Function.Injective (qW : QL bexp m → IWm bexp m K) := by
  intro a b h; simpa [qW] using h
lemma dataW_injective : Function.Injective (dataW : Fin bexp → IWm bexp m K) := by
  intro a b h; simpa [dataW, qW] using h
lemma addrW_injective : Function.Injective (addrW : Fin m → IWm bexp m K) := by
  intro a b h; simpa [addrW, qW] using h

lemma asm_eq_extend (p : Bits (Fin K)) (q : Bits (QL bexp m)) (s : Bits (ScrM bexp m K)) :
    asm p q s = Function.extend qW q (asm p (fun _ => false) s) := by
  funext w
  rcases w with j | qq | v
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]; rfl
  · exact (qW_injective.extend_apply q _ qq).symm
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]; rfl

lemma asm_comp_qW (p : Bits (Fin K)) (q : Bits (QL bexp m)) (s : Bits (ScrM bexp m K)) :
    asm p q s ∘ qW = q := rfl

/-- The address part of the leaf wires. -/
def adr (q : Bits (QL bexp m)) : Bits (Fin m) := q ∘ Sum.inl ∘ Sum.inl

/-! ### The decoder on the interpreter wires -/

/-- The decoder wires inside the interpreter wires. -/
def φD : BW (Fin (K + m)) (nD bexp m K) (DecO bexp) → IWm bexp m K
  | .inl i => Fin.append progW addrW i
  | .inr (.inl j) => dAncW j
  | .inr (.inr o) => dOutW o

lemma φD_injective : Function.Injective (φD : _ → IWm bexp m K) := by
  have ha : Function.Injective (Fin.append (progW : Fin K → IWm bexp m K) addrW) := by
    rw [Fin.append_injective_iff]
    refine ⟨fun a b h => by simpa [progW] using h, addrW_injective, fun i j => ?_⟩
    simp [progW, addrW, qW]
  have hl : ∀ i, (∃ u, Fin.append (progW : Fin K → IWm bexp m K) addrW i = .inl u) ∨
      (∃ a, Fin.append (progW : Fin K → IWm bexp m K) addrW i = addrW a) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j, by simp [progW]⟩
    · exact Or.inr ⟨j, by simp⟩
  rintro (i | j | o) (i' | j' | o') h
  · exact congrArg _ (ha h)
  · exfalso
    obtain ⟨u, hu⟩ | ⟨a, ha'⟩ := hl i
    · simp [φD, hu, dAncW] at h
    · simp [φD, ha', addrW, qW, dAncW] at h
  · exfalso
    obtain ⟨u, hu⟩ | ⟨a, ha'⟩ := hl i
    · simp [φD, hu, dOutW] at h
    · simp [φD, ha', addrW, qW, dOutW] at h
  · exfalso
    obtain ⟨u, hu⟩ | ⟨a, ha'⟩ := hl i'
    · simp [φD, hu, dAncW] at h
    · simp [φD, ha', addrW, qW, dAncW] at h
  · simp [φD, dAncW] at h; rw [h]
  · simp [φD, dAncW, dOutW] at h
  · exfalso
    obtain ⟨u, hu⟩ | ⟨a, ha'⟩ := hl i'
    · simp [φD, hu, dOutW] at h
    · simp [φD, ha', addrW, qW, dOutW] at h
  · simp [φD, dAncW, dOutW] at h
  · simp [φD, dOutW] at h; rw [h]

/-- The interpreter's view of the decoder inputs. -/
lemma comp_φD (p : Bits (Fin K)) (q : Bits (QL bexp m)) (s : Bits (ScrM bexp m K)) :
    asm p q s ∘ φD = BProg.st (decIn m K p (adr q)) (s ∘ Sum.inl) (s ∘ Sum.inr ∘ Sum.inl) := by
  funext u
  rcases u with i | j | o
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [φD, BProg.st, decIn, progW, asm]
    · simp [φD, BProg.st, decIn, addrW, qW, asm, adr]
  · rfl
  · rfl

/-- The decoder's compiled gates on the interpreter wires. -/
noncomputable def decC (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  (decP bexp m K).compile.map (Gate.map φD)

lemma listFn_mapG {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : ι → κ} (hf : Function.Injective f) :
    ∀ (gs : List (Gate ι)) (z : Bits κ),
      Circ.listFn (gs.map (Gate.map f)) z = Function.extend f (Circ.listFn gs (z ∘ f)) z
  | [], z => by simp [Circ.listFn, extend_comp_self hf]
  | g :: gs, z => by
    simp only [List.map_cons, Circ.listFn_cons, Function.comp_apply]
    rw [listFn_mapG hf gs, Gate.fn_map hf]
    have e : (Function.extend f (g.fn (z ∘ f)) z) ∘ f = g.fn (z ∘ f) := by
      funext a; exact hf.extend_apply _ _ a
    rw [e, extend_extend_eq]

/-- **The decoder on a clean scratch**: the outputs are XOR-ed with the decoded lookup state. -/
theorem listFn_decC (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (decC bexp m K) (asm p q (scrY y)) =
      asm p q (scrY fun o => xor (y o) (decOut bexp (decL bexp m K p (adr q)) o)) := by
  unfold decC
  rw [listFn_mapG φD_injective, comp_φD]
  have h0 : (scrY y : Bits (ScrM bexp m K)) ∘ Sum.inl = fun _ => false := rfl
  have h1 : (scrY y : Bits (ScrM bexp m K)) ∘ Sum.inr ∘ Sum.inl = y := rfl
  rw [h0, h1, BProg.listFn_compile, decP_eval]
  funext w
  rcases w with j | qq | (d | o | f)
  · rw [show (Sum.inl j : IWm bexp m K) = φD (.inl (Fin.castAdd m j)) by simp [φD, progW],
      φD_injective.extend_apply]
    simp [BProg.st, decIn, asm, φD, progW]
  · rcases qq with (i | u) | b
    · rw [show (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))) : IWm bexp m K) =
          φD (.inl (Fin.natAdd K i)) by simp [φD, addrW, qW], φD_injective.extend_apply]
      simp [BProg.st, decIn, asm, adr, φD, addrW, qW]
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨u', hu'⟩
        rcases u' with i' | j' | o'
        · revert hu'
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
        · simp [φD, dAncW] at hu'
        · simp [φD, dOutW] at hu')]
      rfl
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨u', hu'⟩
        rcases u' with i' | j' | o'
        · revert hu'
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
        · simp [φD, dAncW] at hu'
        · simp [φD, dOutW] at hu')]
      rfl
  · rw [show (Sum.inr (Sum.inr (Sum.inl d)) : IWm bexp m K) = φD (.inr (.inl d)) from rfl,
      φD_injective.extend_apply]
    rfl
  · rw [show (Sum.inr (Sum.inr (Sum.inr (Sum.inl o))) : IWm bexp m K) = φD (.inr (.inr o))
      from rfl, φD_injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨u', hu'⟩
      rcases u' with i' | j' | o'
      · revert hu'
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
      · simp [φD, dAncW] at hu'
      · simp [φD, dOutW] at hu')]
    rfl

/-! ### The flag test on the interpreter wires -/

/-- The flag-test inputs: the found flag, the data bits, the column bits. -/
def flagInW (i : Fin (1 + 2 * bexp)) : IWm bexp m K :=
  if h0 : i.val = 0 then dOutW fdO
  else if h1 : i.val - 1 < bexp then dataW ⟨i.val - 1, h1⟩
  else dOutW (obO (i.val - 1) (by have := i.isLt; simp only [Prog.k2]; omega))

lemma flagInW_injective : Function.Injective (flagInW : _ → IWm bexp m K) := by
  intro i j h
  apply Fin.ext
  unfold flagInW at h
  split_ifs at h <;> simp [dOutW, fdO, obO, dataW, qW, Fin.ext_iff] at h <;> omega

lemma flagInW_cases (i : Fin (1 + 2 * bexp)) :
    (∃ o, flagInW i = (dOutW o : IWm bexp m K)) ∨ ∃ b, flagInW i = (dataW b : IWm bexp m K) := by
  unfold flagInW
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- The flag-test wires inside the interpreter wires. -/
def φF : BW (Fin (1 + 2 * bexp)) (nF bexp) Unit → IWm bexp m K
  | .inl i => flagInW i
  | .inr (.inl j) => fAncW j
  | .inr (.inr _) => flagW

lemma φF_injective : Function.Injective (φF : _ → IWm bexp m K) := by
  rintro (i | j | u) (i' | j' | u') h
  · exact congrArg _ (flagInW_injective h)
  · exfalso
    rcases flagInW_cases (m := m) (K := K) i with ⟨o, ho⟩ | ⟨b, hb⟩
    · simp [φF, ho, dOutW, fAncW] at h
    · simp [φF, hb, dataW, qW, fAncW] at h
  · exfalso
    rcases flagInW_cases (m := m) (K := K) i with ⟨o, ho⟩ | ⟨b, hb⟩
    · simp [φF, ho, dOutW, flagW, qW] at h
    · simp [φF, hb, dataW, qW, flagW] at h
  · exfalso
    rcases flagInW_cases (m := m) (K := K) i' with ⟨o, ho⟩ | ⟨b, hb⟩
    · simp [φF, ho, dOutW, fAncW] at h
    · simp [φF, hb, dataW, qW, fAncW] at h
  · simp [φF, fAncW] at h; rw [h]
  · simp [φF, fAncW, flagW, qW] at h
  · exfalso
    rcases flagInW_cases (m := m) (K := K) i' with ⟨o, ho⟩ | ⟨b, hb⟩
    · simp [φF, ho, dOutW, flagW, qW] at h
    · simp [φF, hb, dataW, qW, flagW] at h
  · simp [φF, fAncW, flagW, qW] at h
  · rfl

/-- The flag test's compiled gates on the interpreter wires. -/
noncomputable def flC (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  (flagP bexp).compile.map (Gate.map φF)

/-- The value of the flag test: `fd ∧ [x = k]`. -/
def flagVal (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) : Bool :=
  y fdO && decide (∀ b : Fin bexp,
    q (.inr b) = y (obO (bexp + b) (by have := b.isLt; simp only [Prog.k2]; omega)))

/-- The flag wire inside the leaf wires. -/
def flagQ : QL bexp m := .inl (.inr ())

lemma flagInW_zero :
    (flagInW ⟨0, by omega⟩ : IWm bexp m K) = dOutW fdO := by
  simp [flagInW]

lemma flagInW_data (b : ℕ) (hb : b < bexp) :
    (flagInW ⟨1 + b, by omega⟩ : IWm bexp m K) = dataW ⟨b, hb⟩ := by
  unfold flagInW
  split_ifs with h0 h1
  · simp at h0
  · congr 1; ext; simp
  · simp only [Fin.val_mk] at h1; omega

lemma flagInW_col (b : ℕ) (hb : b < bexp) :
    (flagInW ⟨1 + bexp + b, by omega⟩ : IWm bexp m K) =
      dOutW (obO (bexp + b) (by simp only [Prog.k2]; omega)) := by
  unfold flagInW
  split_ifs with h0 h1
  · simp at h0
  · simp only [Fin.val_mk] at h1; omega
  · congr 2; simp only [Fin.val_mk]; omega

lemma flagP_eval_asm (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    (flagP bexp).eval ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl) () =
      flagVal q y := by
  rw [flagP_eval]
  set u := (asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl
  have h0 : extX u 0 = y fdO := by
    simp only [extX, u, Function.comp_apply, φF]
    rw [dif_pos (by omega), flagInW_zero]
    rfl
  have h1 : ∀ b (hb : b < bexp), extX u (1 + b) = q (.inr ⟨b, hb⟩) := by
    intro b hb
    simp only [extX, u, Function.comp_apply, φF]
    rw [dif_pos (by omega), flagInW_data b hb]
    rfl
  have h2 : ∀ b (hb : b < bexp), extX u (1 + bexp + b) =
      y (obO (bexp + b) (by simp only [Prog.k2]; omega)) := by
    intro b hb
    simp only [extX, u, Function.comp_apply, φF]
    rw [dif_pos (by omega), flagInW_col b hb]
    rfl
  unfold flagVal
  rw [h0]
  congr 1
  rw [decide_eq_decide]
  constructor
  · intro h b
    have := h b.val b.isLt
    rw [h1 _ b.isLt, h2 _ b.isLt] at this
    exact this
  · intro h b hb
    rw [h1 _ hb, h2 _ hb]
    exact h ⟨b, hb⟩

/-- **The flag test on a clean scratch.** -/
theorem listFn_flC (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (flC bexp m K) (asm p q (scrY y)) =
      asm p (Function.update q flagQ (xor (q flagQ) (flagVal q y))) (scrY y) := by
  unfold flC
  rw [listFn_mapG φF_injective]
  have hz : (asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF =
      BProg.st ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl) (fun _ => false)
        (fun _ => q flagQ) := by
    funext u
    rcases u with i | j | o
    · rfl
    · rfl
    · rfl
  have hval : (flagP bexp).eval ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl) () =
      flagVal q y := flagP_eval_asm p q y
  rw [hz, BProg.listFn_compile]
  have hu : (BProg.st ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl)
      (fun _ => false) fun o : Unit => xor (q flagQ)
      ((flagP bexp).eval ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF ∘ Sum.inl) o) :
      Bits (BW (Fin (1 + 2 * bexp)) (nF bexp) Unit)) =
      Function.update ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ φF) (.inr (.inr ()))
        (xor (q flagQ) (flagVal q y)) := by
    rw [hz]
    funext u
    rcases u with i | j | o
    · rfl
    · rfl
    · cases o; simp [BProg.st, hval]
  rw [hu, extend_update φF_injective]
  funext w
  by_cases hw : w = φF (.inr (.inr ()))
  · subst hw
    rw [Function.update_self]
    show _ = Function.update q flagQ (xor (q flagQ) (flagVal q y)) flagQ
    rw [Function.update_self]
  · rw [Function.update_of_ne hw]
    rcases w with j | qq | v
    · rfl
    · show q qq = Function.update q flagQ _ qq
      rw [Function.update_of_ne (by rintro rfl; exact hw rfl)]
    · rfl

/-! ### The data operation -/

/-- The column bits of decoder outputs. -/
def kOf (y : Bits (DecO bexp)) (b : Fin bexp) : Bool :=
  y (obO (bexp + b) (by have := b.isLt; simp only [Prog.k2]; omega))
/-- The row bits of decoder outputs. -/
def iOf (y : Bits (DecO bexp)) (b : Fin bexp) : Bool :=
  y (obO b (by have := b.isLt; simp only [Prog.k2]; omega))

/-- XOR into the data part of the leaf wires. -/
def xorData (c : Bits (Fin bexp)) (q : Bits (QL bexp m)) : Bits (QL bexp m) :=
  Sum.elim (q ∘ Sum.inl) (bxor (q ∘ Sum.inr) c)

/-- The classical part of the data operation: flag test and flip, `x ⊕= k`, `x ⊕= i`. -/
noncomputable def dataCl (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  flC bexp m K ++ [Gate.x flagW] ++ Circ.cxReg kW dataW ++ Circ.cxReg iW dataW

/-- **The data operation**: the classical part, then `S` on the part bit and `Z` on the sign. -/
noncomputable def dataOp (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  dataCl bexp m K ++ [Gate.s partW, Gate.z osW]

/-- The leaf wires after the data operation with decoder outputs `y`. -/
def stepQ (y : Bits (DecO bexp)) (q : Bits (QL bexp m)) : Bits (QL bexp m) :=
  xorData (iOf y) (xorData (kOf y)
    (Function.update q flagQ (!(xor (q flagQ) (flagVal q y)))))

lemma listFn_x_flag (p : Bits (Fin K)) (q : Bits (QL bexp m)) (s : Bits (ScrM bexp m K)) :
    Circ.listFn [Gate.x flagW] (asm p q s) = asm p (Function.update q flagQ (!q flagQ)) s := by
  simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id]
  funext w
  simp only [Gate.fn, xFun]
  by_cases hw : w = flagW
  · subst hw
    rw [Function.update_self]
    show _ = Function.update q flagQ (!q flagQ) flagQ
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hw]
    rcases w with j | qq | v
    · rfl
    · show q qq = Function.update q flagQ _ qq
      rw [Function.update_of_ne (by rintro rfl; exact hw rfl)]
    · rfl

lemma listFn_cx_data (c : Fin bexp → IWm bexp m K) (hc : ∀ b, ∃ o, c b = dOutW o)
    (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (Circ.cxReg c dataW) (asm p q (scrY y)) =
      asm p (xorData ((asm p q (scrY y) : Bits (IWm bexp m K)) ∘ c) q) (scrY y) := by
  rw [Circ.listFn_cxReg dataW_injective (fun i j => by
    obtain ⟨o, ho⟩ := hc i
    rw [ho]; simp [dOutW, dataW, qW])]
  funext w
  rcases w with j | qq | v
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨b, hb⟩; simp [dataW, qW] at hb)]; rfl
  · rcases qq with a | b
    · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨b, hb⟩; simp [dataW, qW] at hb)]; rfl
    · rw [show (Sum.inr (Sum.inl (Sum.inr b)) : IWm bexp m K) = dataW b from rfl,
        regSet_apply_image dataW_injective]
      rfl
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨b, hb⟩; simp [dataW, qW] at hb)]; rfl

lemma listFn_phases (z : Bits (IWm bexp m K)) :
    Circ.listFn [Gate.s (partW : IWm bexp m K), Gate.z osW] z = z := rfl

/-- **The classical part of the data operation on a clean scratch.** -/
theorem listFn_dataCl (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (dataCl bexp m K) (asm p q (scrY y)) = asm p (stepQ y q) (scrY y) := by
  unfold dataCl
  simp only [Circ.listFn_append, Function.comp_apply]
  rw [listFn_flC, listFn_x_flag, listFn_cx_data kW (fun b => ⟨_, rfl⟩),
    listFn_cx_data iW (fun b => ⟨_, rfl⟩)]
  unfold stepQ
  have e1 : (asm p (xorData ((asm p (Function.update (Function.update q flagQ
      (xor (q flagQ) (flagVal q y))) flagQ (!(Function.update q flagQ (xor (q flagQ)
        (flagVal q y)) flagQ))) (scrY y) : Bits (IWm bexp m K)) ∘ kW) (Function.update
      (Function.update q flagQ (xor (q flagQ) (flagVal q y))) flagQ
        (!(Function.update q flagQ (xor (q flagQ) (flagVal q y)) flagQ)))) (scrY y) :
      Bits (IWm bexp m K)) ∘ iW = iOf y := rfl
  have e2 : (asm p (Function.update (Function.update q flagQ (xor (q flagQ) (flagVal q y))) flagQ
      (!(Function.update q flagQ (xor (q flagQ) (flagVal q y)) flagQ))) (scrY y) :
      Bits (IWm bexp m K)) ∘ kW = kOf y := rfl
  rw [e1, e2, Function.update_idem, Function.update_self]

/-- **The data operation on a clean scratch.** -/
theorem listFn_dataOp (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (dataOp bexp m K) (asm p q (scrY y)) = asm p (stepQ y q) (scrY y) := by
  unfold dataOp
  rw [Circ.listFn_append, Function.comp_apply, listFn_dataCl, listFn_phases]

/-- The phase of the data operation. -/
def phY (y : Bits (DecO bexp)) : ℂ :=
  (if y (obO (2 * bexp) (by simp only [Prog.k2]; omega)) then Complex.I else 1) *
    (if y osO then -1 else 1)

lemma noH_cxReg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (c t : Fin n → ι) :
    Circ.NoH (Circ.cxReg c t) :=
  fun g hg => (Circ.cxReg_classical c t g hg).isH

lemma noH_flC : Circ.NoH (flC bexp m K) := by
  intro g hg
  simp only [flC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := (BProg.classical_compile _ g₀ hg₀).isH
  cases g₀ <;> simp_all [Gate.isH, Gate.map]

lemma noH_decC : Circ.NoH (decC bexp m K) := by
  intro g hg
  simp only [decC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := (BProg.classical_compile _ g₀ hg₀).isH
  cases g₀ <;> simp_all [Gate.isH, Gate.map]

lemma classical_flC : ∀ g ∈ flC bexp m K, Circ.Classical g := by
  intro g hg
  simp only [flC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_compile _ g₀ hg₀
  cases g₀ <;> first | trivial | exact this.elim

lemma classical_decC : ∀ g ∈ decC bexp m K, Circ.Classical g := by
  intro g hg
  simp only [decC, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_compile _ g₀ hg₀
  cases g₀ <;> first | trivial | exact this.elim

lemma classical_dataCl : ∀ g ∈ dataCl bexp m K, Circ.Classical g := by
  intro g hg
  simp only [dataCl, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | h) | h) | h
  · exact classical_flC g h
  · subst h; trivial
  · exact Circ.cxReg_classical _ _ g h
  · exact Circ.cxReg_classical _ _ g h

lemma noH_dataOp : Circ.NoH (dataOp bexp m K) := by
  intro g hg
  simp only [dataOp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h
  · exact (classical_dataCl g h).isH
  · subst h; rfl
  · subst h; rfl

lemma listPh_classical_list {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι))
    (h : ∀ g ∈ gs, Circ.Classical g) (z : Bits ι) : Circ.listPh gs z = 1 :=
  Circ.listPh_classical gs h z

/-- **The phase of the data operation on a clean scratch.** -/
theorem listPh_dataOp (p : Bits (Fin K)) (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listPh (dataOp bexp m K) (asm p q (scrY y)) = phY y := by
  unfold dataOp
  rw [Circ.listPh_append, Circ.listPh_classical _ classical_dataCl, mul_one, listFn_dataCl]
  simp only [Circ.listPh, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, Gate.ph,
    phaseOn, mul_one]
  unfold phY
  rw [one_mul, mul_comm]
  rfl

/-! ### The middle block -/

/-- **The middle block**: decode, the data operation, erase the decoded tuple. -/
noncomputable def midL (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  decC bexp m K ++ dataOp bexp m K ++ decC bexp m K

lemma noH_midL : Circ.NoH (midL bexp m K) := by
  intro g hg
  simp only [midL, List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact (classical_decC g h).isH
  · exact noH_dataOp g h
  · exact (classical_decC g h).isH

lemma adr_xorData (c : Bits (Fin bexp)) (q : Bits (QL bexp m)) : adr (xorData c q) = adr q := rfl

lemma adr_stepQ (y : Bits (DecO bexp)) (q : Bits (QL bexp m)) : adr (stepQ y q) = adr q := by
  unfold stepQ
  rw [adr_xorData, adr_xorData]
  funext i
  simp only [adr, Function.comp_apply]
  rw [Function.update_of_ne (by simp [flagQ])]

/-- The lookup state of a programme at the address of the leaf wires. -/
def lkQ (p : Bits (Fin K)) (q : Bits (QL bexp m)) : LSt := decL bexp m K p (adr q)

/-- **The middle block on a clean scratch.** -/
theorem listFn_midL (p : Bits (Fin K)) (q : Bits (QL bexp m)) :
    Circ.listFn (midL bexp m K) (asm p q (scrY fun _ => false)) =
      asm p (stepQ (decOut bexp (lkQ p q)) q) (scrY fun _ => false) := by
  unfold midL
  simp only [Circ.listFn_append, Function.comp_apply]
  rw [listFn_decC]
  have e1 : (fun o => xor false (decOut bexp (decL bexp m K p (adr q)) o)) =
      decOut bexp (lkQ p q) := by
    funext o; simp [lkQ]
  rw [e1, listFn_dataOp, listFn_decC, adr_stepQ]
  congr 2
  funext o
  simp [lkQ]

/-- **The phase of the middle block on a clean scratch.** -/
theorem listPh_midL (p : Bits (Fin K)) (q : Bits (QL bexp m)) :
    Circ.listPh (midL bexp m K) (asm p q (scrY fun _ => false)) =
      phY (decOut bexp (lkQ p q)) := by
  unfold midL
  rw [Circ.listPh_append, Circ.listPh_append, Circ.listPh_classical _ classical_decC,
    Circ.listPh_classical _ classical_decC, listFn_decC]
  have e1 : (fun o => xor false (decOut bexp (decL bexp m K p (adr q)) o)) =
      decOut bexp (lkQ p q) := by
    funext o; simp [lkQ]
  rw [e1, listPh_dataOp]
  simp

/-! ### Comparison with the branch operators -/

/-- The basis map of a branch operator. -/
def σL : LSt → Bits (Unit ⊕ Fin bexp) → Bits (Unit ⊕ Fin bexp)
  | .rem _ => xFun Prog.fL
  | .found p _ => Prog.stepX (Prog.coordOf bexp p).1 (Prog.coordOf bexp p).2.1 ∘
      Prog.stepT (Prog.coordOf bexp p).2.1

/-- The phase of a branch operator. -/
noncomputable def τL (bexp : ℕ) : LSt → ℂ
  | .rem _ => 1
  | .found p s => Prog.phs (Prog.coordOf bexp p) s

lemma MsL_eq (L : LSt) :
    (Prog.MsL L : Op (Unit ⊕ Fin bexp)) = mono (σL L) fun _ => τL bexp L := by
  cases L with
  | rem r => rfl
  | found p s =>
    rw [show (Prog.MsL (.found p s) : Op (Unit ⊕ Fin bexp)) = Prog.phs (Prog.coordOf bexp p) s •
      (mono (Prog.stepX (Prog.coordOf bexp p).1 (Prog.coordOf bexp p).2.1) (fun _ => 1) *
        mono (Prog.stepT (Prog.coordOf bexp p).2.1) fun _ => 1) from rfl]
    rw [mono_mul_mono]
    ext a b
    simp [Matrix.smul_apply, mono_apply, σL, τL]

lemma eL_inl (i : Fin m) : (Prog.eL (bexp := bexp) (Sum.inl i) : QL bexp m) = .inl (.inl i) := rfl
lemma eL_inr_inl (u : Unit) : (Prog.eL (m := m) (bexp := bexp) (Sum.inr (Sum.inl u)) : QL bexp m) =
    .inl (.inr u) := rfl
lemma eL_inr_inr (b : Fin bexp) : (Prog.eL (m := m) (Sum.inr (Sum.inr b)) : QL bexp m) = .inr b :=
  rfl

/-- **The circuit's step is the branch operator's basis map.** -/
lemma stepQ_eL (L : LSt) (q : Bits (QL bexp m)) :
    stepQ (decOut bexp L) q ∘ Prog.eL =
      Sum.elim (q ∘ Prog.eL ∘ Sum.inl) (σL L (q ∘ Prog.eL ∘ Sum.inr)) := by
  funext v
  rcases v with i | u | b
  · show stepQ (decOut bexp L) q (.inl (.inl i)) = q (.inl (.inl i))
    unfold stepQ xorData
    simp only [Sum.elim_inl, Function.comp_apply]
    rw [Function.update_of_ne (by simp [flagQ])]
  · cases u
    show stepQ (decOut bexp L) q flagQ = σL L (q ∘ Prog.eL ∘ Sum.inr) (.inl ())
    unfold stepQ xorData
    simp only [flagQ, Sum.elim_inl, Function.comp_apply, Function.update_self]
    cases L with
    | rem r =>
      simp [σL, flagVal, decOut, xFun, Prog.fL, fdO]
      rfl
    | found p s =>
      simp only [σL, Function.comp_apply, Prog.stepX, Prog.stepT, Sum.elim_inl, Prog.fL]
      have hv : flagVal q (decOut bexp (.found p s)) =
          decide ((q ∘ Prog.eL ∘ Sum.inr) ∘ Sum.inr = (Prog.coordOf bexp p).2.1) := by
        unfold flagVal
        simp only [decOut, fdO, obO, Sum.elim_inl, Sum.elim_inr, Bool.true_and]
        rw [decide_eq_decide, funext_iff]
        rfl
      rw [hv]
      have e : q (Prog.eL (Sum.inr (Sum.inl ()))) = q (Sum.inl (Sum.inr ())) := rfl
      rw [e]
      simp only [ne_eq, decide_not]
      cases q (Sum.inl (Sum.inr ())) <;>
        cases decide ((q ∘ Prog.eL ∘ Sum.inr) ∘ Sum.inr = (Prog.coordOf bexp p).2.1) <;> rfl
  · show stepQ (decOut bexp L) q (.inr b) = σL L (q ∘ Prog.eL ∘ Sum.inr) (.inr b)
    unfold stepQ xorData
    simp only [Sum.elim_inr, Function.comp_apply, bxor]
    rw [Function.update_of_ne (by simp [flagQ])]
    cases L with
    | rem r =>
      simp [σL, decOut, kOf, iOf, xFun, Prog.fL]
      rfl
    | found p s =>
      simp only [σL, Function.comp_apply, Prog.stepX, Prog.stepT, Sum.elim_inr, bxor, kOf, iOf,
        decOut, obO, Sum.elim_inl, Prog.coordOf]
      have e : q (Prog.eL (Sum.inr (Sum.inr b))) = q (Sum.inr b) := rfl
      rw [e]
      cases q (Sum.inr b) <;> cases p.testBit (bexp + b) <;> cases p.testBit b <;> rfl

lemma phY_decOut (L : LSt) : phY (decOut bexp L) = τL bexp L := by
  cases L with
  | rem r => simp [phY, decOut, τL]
  | found p s =>
    simp only [phY, decOut, obO, osO, Sum.elim_inr, Sum.elim_inl, τL, Prog.phs, Prog.coordOf]
    ring

/-! ### The leaf operator of a programme -/

/-- The selected branch operators of the decoded lookup states. -/
noncomputable def selL (p : Bits (Fin K)) : Op (Fin m ⊕ (Unit ⊕ Fin bexp)) :=
  selectOp fun a => Prog.MsL (decL bexp m K p a)

/-- **The microleaf semantics of a programme**: `H · Σ_a |a⟩⟨a| ⊗ MsL (decL p a) · H` on
`(address ⊕ flag) ⊕ data`. -/
noncomputable def csemL (bexp m K : ℕ) (p : Bits (Fin K)) : Op (QL bexp m) :=
  liftOp Prog.eL (Logical.HcG m (Unit ⊕ Fin bexp) * selL p * Logical.HcG m (Unit ⊕ Fin bexp))

lemma csemL_mem_unitaryGroup (p : Bits (Fin K)) :
    csemL bexp m K p ∈ Matrix.unitaryGroup (Bits (QL bexp m)) ℂ :=
  liftOp_mem_unitaryGroup Prog.eL.injective (mul_mem (mul_mem Logical.HcG_mem_unitaryGroup
    (selectOp_mem_unitaryGroup' _ fun a => Prog.MsL_mem_unitaryGroup _)) Logical.HcG_mem_unitaryGroup)

/-- **On the unary encoding the microleaf semantics is the leaf circuit of Section 4.** -/
theorem csemL_encL (nq : Prog.LQb bexp → ℤ) (h : (encList bexp nq).length ≤ K) :
    csemL bexp m K (encL bexp K nq) = Prog.leafU nq := by
  have e : (fun a => Prog.MsL (decL bexp m K (encL bexp K nq) a)) = Prog.Ms (m := m) nq := by
    funext a
    rw [decL_encL bexp K nq h]
    rfl
  unfold csemL selL Prog.leafU Prog.leafOp
  rw [e]

lemma liftOp_eL_apply (X : Op (Fin m ⊕ (Unit ⊕ Fin bexp))) (q q' : Bits (QL bexp m)) :
    liftOp Prog.eL X q q' = X (q ∘ Prog.eL) (q' ∘ Prog.eL) := by
  rw [liftOp_apply Prog.eL.injective, if_pos]
  intro k hk
  exact absurd ⟨Prog.eL.symm k, by simp⟩ hk

lemma eL_comp_inj {q q' : Bits (QL bexp m)} (h : q ∘ Prog.eL = q' ∘ Prog.eL) : q = q' := by
  funext v
  have := congrFun h (Prog.eL.symm v)
  simpa using this

/-- The entries of the lifted selected branch operators. -/
lemma liftOp_selL_apply (p : Bits (Fin K)) (q'' q : Bits (QL bexp m)) :
    liftOp Prog.eL (selL p) q'' q =
      if q'' = stepQ (decOut bexp (lkQ p q)) q then τL bexp (lkQ p q) else 0 := by
  rw [liftOp_eL_apply]
  unfold selL selectOp
  simp only [Matrix.of_apply]
  have hadr : (q ∘ Prog.eL) ∘ Sum.inl = adr q := rfl
  by_cases h1 : (q'' ∘ Prog.eL) ∘ Sum.inl = (q ∘ Prog.eL) ∘ Sum.inl
  · rw [if_pos h1, MsL_eq, mono_apply, h1, hadr]
    have hl : decL bexp m K p (adr q) = lkQ p q := rfl
    rw [hl]
    have key : ((q'' ∘ Prog.eL) ∘ Sum.inr = σL (lkQ p q) ((q ∘ Prog.eL) ∘ Sum.inr)) ↔
        q'' = stepQ (decOut bexp (lkQ p q)) q := by
      constructor
      · intro h2
        apply eL_comp_inj
        rw [stepQ_eL]
        funext v
        rcases v with i | w
        · exact congrFun h1 i
        · exact congrFun h2 w
      · rintro rfl
        rw [stepQ_eL]
        rfl
    by_cases h2 : (q'' ∘ Prog.eL) ∘ Sum.inr = σL (lkQ p q) ((q ∘ Prog.eL) ∘ Sum.inr)
    · rw [if_pos h2, if_pos (key.1 h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (key.2 h))]
  · rw [if_neg h1, if_neg]
    rintro rfl
    apply h1
    rw [stepQ_eL]
    rfl

/-! ### The block identity on a clean scratch -/

/-- The embedding of the leaf wires with programme `p` and scratch `s`. -/
noncomputable def Emb (p : Bits (Fin K)) (s : Bits (ScrM bexp m K)) :
    Matrix (Bits (IWm bexp m K)) (Bits (QL bexp m)) ℂ :=
  bemb fun q => asm p q s

lemma asm_injective (p : Bits (Fin K)) (s : Bits (ScrM bexp m K)) :
    Function.Injective fun q : Bits (QL bexp m) => asm p q s := by
  intro q q' h
  funext v
  exact congrFun h (.inr (.inl v))

/-- **The middle block on a clean scratch is the selected branch operators.** -/
theorem listOp_midL_Emb (p : Bits (Fin K)) :
    Circ.listOp (midL bexp m K) * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * liftOp Prog.eL (selL p) := by
  rw [Circ.listOp_eq_mono _ noH_midL]
  ext z q
  rw [Emb, mul_bemb_apply, mono_apply, listFn_midL, listPh_midL, bemb_mul_apply]
  by_cases hz : z = asm p (stepQ (decOut bexp (lkQ p q)) q) (scrY fun _ => false)
  · rw [if_pos hz, Finset.sum_eq_single (stepQ (decOut bexp (lkQ p q)) q)]
    · rw [if_pos hz, liftOp_selL_apply, if_pos rfl, phY_decOut]
    · intro q'' _ hq''
      rw [if_neg]
      intro h
      exact hq'' (asm_injective p _ (h.symm.trans hz))
    · simp
  · rw [if_neg hz]
    symm
    apply Finset.sum_eq_zero
    intro q'' _
    split_ifs with h
    · rw [liftOp_selL_apply, if_neg]
      rintro rfl
      exact hz h
    · rfl

/-- A lifted operator commutes with the embedding of its wires into a background. -/
lemma liftOp_mul_bemb_extend {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f) (X : Op ι) (bg : Bits κ) :
    liftOp f X * bemb (fun x => Function.extend f x bg) =
      bemb (fun x => Function.extend f x bg) * X := by
  ext z x
  have hag : AgreeOff f z (Function.extend f x bg) ↔ AgreeOff f z bg :=
    ⟨fun h => h.trans (agreeOff_extend x bg), fun h => h.trans (agreeOff_extend x bg).symm⟩
  rw [mul_bemb_apply, liftOp_apply hf, Function.extend_comp hf, bemb_mul_apply]
  by_cases h : AgreeOff f z bg
  · rw [if_pos (hag.2 h)]
    have hz : z = Function.extend f (z ∘ f) bg := (agreeOff_iff_eq_extend hf z bg).1 h
    rw [Finset.sum_eq_single (z ∘ f)]
    · rw [if_pos hz]
    · intro y _ hy
      rw [if_neg]
      intro h'
      apply hy
      rw [h', Function.extend_comp hf]
    · simp
  · rw [if_neg (fun h' => h (hag.1 h'))]
    symm
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    intro h'
    apply h
    rw [h']
    exact agreeOff_extend y bg

lemma liftOp_qW_Emb (X : Op (QL bexp m)) (p : Bits (Fin K)) (s : Bits (ScrM bexp m K)) :
    liftOp qW X * Emb p s = Emb p s * X := by
  have h : (fun q : Bits (QL bexp m) => asm p q s) =
      fun q => Function.extend qW q (asm p (fun _ => false) s) := by
    funext q; exact asm_eq_extend p q s
  unfold Emb
  rw [h]
  exact liftOp_mul_bemb_extend qW_injective X _

/-- The Hadamards on the address wires. -/
noncomputable def hA (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  (Circ.hLayer (Logical.coinW m (Unit ⊕ Fin bexp))).map (Gate.map (qW ∘ Prog.eL))

lemma listOp_hA :
    Circ.listOp (hA bexp m K) = liftOp qW (liftOp Prog.eL (Logical.HcG m (Unit ⊕ Fin bexp))) := by
  unfold hA
  rw [Circ.listOp_map (qW_injective.comp Prog.eL.injective), liftOp_comp qW_injective
    Prog.eL.injective]
  rfl

/-- **The interpreter.** -/
noncomputable def ipL (bexp m K : ℕ) : List (Gate (IWm bexp m K)) :=
  hA bexp m K ++ midL bexp m K ++ hA bexp m K

/-- **The interpreter on a clean scratch is the microleaf semantics of its programme.** -/
theorem listOp_ipL_Emb (p : Bits (Fin K)) :
    Circ.listOp (ipL bexp m K) * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * csemL bexp m K p := by
  unfold ipL csemL
  rw [Circ.listOp_append, Circ.listOp_append, listOp_hA, liftOp_mul Prog.eL.injective,
    liftOp_mul Prog.eL.injective]
  simp only [Matrix.mul_assoc]
  rw [liftOp_qW_Emb, ← Matrix.mul_assoc (Circ.listOp (midL bexp m K)), listOp_midL_Emb,
    Matrix.mul_assoc, ← Matrix.mul_assoc (liftOp qW _), liftOp_qW_Emb]
  simp only [Matrix.mul_assoc]

/-! ### Preservation of the programme register and the scratch -/

/-- The wires changed by the data operation: the flag and the data. -/
def DataW (v : IWm bexp m K) : Prop := v = flagW ∨ ∃ b, v = dataW b

lemma notOut_of_ne {I O : Type*} {ng : ℕ} (u : BW I ng O) (h : ∀ o, u ≠ .inr (.inr o)) :
    BProg.NotOut u := h

lemma listFn_flC_other (z : Bits (IWm bexp m K)) (v : IWm bexp m K) (hv : v ≠ flagW) :
    Circ.listFn (flC bexp m K) z v = z v := by
  unfold flC
  rw [listFn_mapG φF_injective]
  by_cases hr : ∃ u, φF u = v
  · obtain ⟨u, rfl⟩ := hr
    rw [φF_injective.extend_apply]
    have hu : BProg.NotOut u := by
      intro o ho
      subst ho
      exact hv rfl
    rw [BProg.listFn_compile_notOut _ _ _ hu]
    rfl
  · rw [Function.extend_apply' _ _ _ hr]

lemma listFn_dataOp_other (z : Bits (IWm bexp m K)) (v : IWm bexp m K) (hv : ¬ DataW v) :
    Circ.listFn (dataOp bexp m K) z v = z v := by
  have hf : v ≠ flagW := fun h => hv (Or.inl h)
  have hd : ¬ ∃ b, dataW b = v := fun ⟨b, hb⟩ => hv (Or.inr ⟨b, hb.symm⟩)
  unfold dataOp dataCl
  simp only [Circ.listFn_append, Function.comp_apply, listFn_phases]
  rw [Circ.listFn_cxReg dataW_injective (fun i j => by simp [iW, dOutW, dataW, qW]),
    regSet_apply_of_not_mem _ _ _ hd,
    Circ.listFn_cxReg dataW_injective (fun i j => by simp [kW, dOutW, dataW, qW]),
    regSet_apply_of_not_mem _ _ _ hd]
  simp only [Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn, xFun]
  rw [Function.update_of_ne hf, listFn_flC_other z v hf]

lemma not_dataW_φD (u : BW (Fin (K + m)) (nD bexp m K) (DecO bexp)) :
    ¬ DataW (φD u : IWm bexp m K) := by
  rintro (h | ⟨b, h⟩)
  · rcases u with i | j | o
    · revert h
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [φD, progW, addrW, qW, flagW]
    · simp [φD, dAncW, flagW, qW] at h
    · simp [φD, dOutW, flagW, qW] at h
  · rcases u with i | j | o
    · revert h
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [φD, progW, addrW, qW, dataW]
    · simp [φD, dAncW, dataW, qW] at h
    · simp [φD, dOutW, dataW, qW] at h

/-- **The middle block preserves every wire but the flag and the data**, for every input. -/
theorem listFn_midL_other (z : Bits (IWm bexp m K)) (v : IWm bexp m K) (hv : ¬ DataW v) :
    Circ.listFn (midL bexp m K) z v = z v := by
  unfold midL
  simp only [Circ.listFn_append, Function.comp_apply]
  set z1 := Circ.listFn (decC bexp m K) z with hz1
  set z2 := Circ.listFn (dataOp bexp m K) z1 with hz2
  have hD : ∀ (y : Bits (IWm bexp m K)) (u : BW (Fin (K + m)) (nD bexp m K) (DecO bexp)),
      Circ.listFn (decC bexp m K) y (φD u) = Circ.listFn (decP bexp m K).compile (y ∘ φD) u := by
    intro y u
    unfold decC
    rw [listFn_mapG φD_injective, φD_injective.extend_apply]
  have hN : ∀ (y : Bits (IWm bexp m K)) (w : IWm bexp m K), (¬ ∃ u, φD u = w) →
      Circ.listFn (decC bexp m K) y w = y w := by
    intro y w hw
    unfold decC
    rw [listFn_mapG φD_injective, Function.extend_apply' _ _ _ hw]
  have h21 : ∀ u, z2 (φD u) = z1 (φD u) := fun u => listFn_dataOp_other z1 _ (not_dataW_φD u)
  have h1z : ∀ u, BProg.NotOut u → z1 (φD u) = z (φD u) := by
    intro u hu
    rw [hz1, hD, BProg.listFn_compile_notOut _ _ _ hu]
    rfl
  by_cases hr : ∃ u, φD u = v
  · obtain ⟨u, rfl⟩ := hr
    rw [hD]
    rcases u with i | j | o
    · rw [BProg.listFn_compile_notOut _ _ _ (fun o h => by cases h)]
      show z2 (φD _) = _
      rw [h21, h1z _ (fun o h => by cases h)]
    · rw [BProg.listFn_compile_notOut _ _ _ (fun o h => by cases h)]
      show z2 (φD _) = _
      rw [h21, h1z _ (fun o h => by cases h)]
    · rw [BProg.listFn_compile_out]
      have hc : Circ.listFn (decP bexp m K).fwd (z2 ∘ φD) (BProg.sigW ((decP bexp m K).out o)) =
          Circ.listFn (decP bexp m K).fwd (z ∘ φD) (BProg.sigW ((decP bexp m K).out o)) := by
        apply BProg.listFn_fwd_congr
        intro w hw
        show z2 (φD w) = z (φD w)
        rw [h21, h1z w hw]
      rw [hc]
      show xor (z2 (φD (.inr (.inr o)))) _ = _
      rw [h21, hz1, hD, BProg.listFn_compile_out]
      simp only [Function.comp_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [hN _ _ hr, hz2, listFn_dataOp_other z1 v hv, hz1, hN _ _ hr]

/-! ### The interpreter is block diagonal in the programme register and the scratch -/

/-- The programme and scratch wires. -/
def PS (v : IWm bexp m K) : Prop := ∀ q, v ≠ qW q

/-- Entries vanish unless both states agree on `S`. -/
def KeepsE {ι : Type*} (S : ι → Prop) (X : Matrix (Bits ι) (Bits ι) ℂ) : Prop :=
  ∀ z z', X z z' ≠ 0 → ∀ v, S v → z v = z' v

lemma KeepsE.mul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Prop} {X Y : Matrix (Bits ι) (Bits ι) ℂ}
    (hX : KeepsE S X) (hY : KeepsE S Y) : KeepsE S (X * Y) := by
  intro z z' h v hv
  rw [Matrix.mul_apply] at h
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hu
  have h2 := right_ne_zero_of_mul hu
  rw [hX z u h1 v hv, hY u z' h2 v hv]

lemma keepsE_hA : KeepsE PS (Circ.listOp (hA bexp m K)) := by
  intro z z' h v hv
  rw [listOp_hA, liftOp_apply qW_injective] at h
  by_cases ha : AgreeOff qW z z'
  · exact ha v (fun ⟨q, hq⟩ => hv q hq.symm)
  · rw [if_neg ha] at h; exact absurd rfl h

lemma keepsE_midL : KeepsE PS (Circ.listOp (midL bexp m K)) := by
  intro z z' h v hv
  rw [Circ.listOp_eq_mono _ noH_midL, mono_apply] at h
  by_cases hz : z = Circ.listFn (midL bexp m K) z'
  · rw [hz, listFn_midL_other z' v (by
      rintro (h' | ⟨b, h'⟩)
      · exact hv _ h'
      · exact hv _ h')]
  · rw [if_neg hz] at h; exact absurd rfl h

lemma keepsE_ipL : KeepsE PS (Circ.listOp (ipL bexp m K)) := by
  unfold ipL
  rw [Circ.listOp_append, Circ.listOp_append]
  exact keepsE_hA.mul (keepsE_midL.mul keepsE_hA)

/-- The interpreter restricted to a programme value and a scratch value. -/
noncomputable def Ym (p : Bits (Fin K)) (s : Bits (ScrM bexp m K)) : Op (QL bexp m) :=
  Matrix.of fun q q' => Circ.listOp (ipL bexp m K) (asm p q s) (asm p q' s)

lemma asm_decomp (z : Bits (IWm bexp m K)) :
    z = asm (z ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr) := by
  funext v; rcases v with j | q | s <;> rfl

/-- **The interpreter is block diagonal** in the programme register and the scratch. -/
theorem listOp_ipL_apply (z z' : Bits (IWm bexp m K)) :
    Circ.listOp (ipL bexp m K) z z' =
      if z ∘ Sum.inl = z' ∘ Sum.inl ∧ z ∘ Sum.inr ∘ Sum.inr = z' ∘ Sum.inr ∘ Sum.inr then
        Ym (z' ∘ Sum.inl) (z' ∘ Sum.inr ∘ Sum.inr) (z ∘ Sum.inr ∘ Sum.inl) (z' ∘ Sum.inr ∘ Sum.inl)
      else 0 := by
  split_ifs with h
  · unfold Ym
    rw [Matrix.of_apply]
    conv_lhs => rw [asm_decomp z, asm_decomp z', h.1, h.2]
  · by_contra hne
    apply h
    have hk := keepsE_ipL z z' hne
    refine ⟨funext fun j => hk (.inl j) (fun q hq => by cases hq),
      funext fun s => hk (.inr (.inr s)) (fun q hq => by cases hq)⟩

/-- **On a clean scratch the restriction is the microleaf semantics.** -/
theorem Ym_clean (p : Bits (Fin K)) : Ym p (fun _ => false) = csemL bexp m K p := by
  ext q q'
  have h := congrFun (congrFun (listOp_ipL_Emb (bexp := bexp) (m := m) p) (asm p q (scrY
    fun _ => false))) q'
  rw [Emb, mul_bemb_apply, bemb_mul_apply_of_injective (asm_injective p _)] at h
  rw [scrY_zero] at h
  unfold Ym
  rw [Matrix.of_apply, h]

/-! ### Size of the interpreter -/

/-- **Length of the interpreter** (polynomial in `m`, `bexp`, `K`: `nD = 2 + (13 + 7m + 4 k2) K`,
`nF = 2 bexp`). -/
theorem length_ipL :
    (ipL bexp m K).length ≤ 2 * m + 16 * nD bexp m K + 8 * nF bexp + 6 * bexp + 12 := by
  have hD := BProg.length_compile_le (decP bexp m K)
  have hF := BProg.length_compile_le (flagP bexp)
  have hcD : Fintype.card (DecO bexp) = 2 * bexp + 3 := by
    simp [DecO, Prog.k2]; ring
  rw [hcD] at hD
  simp only [Fintype.card_unit] at hF
  have hA' : (hA bexp m K).length = m := by
    simp [hA, Circ.hLayer, Logical.coinW]
  have hcx : ∀ c : Fin bexp → IWm bexp m K, (Circ.cxReg c dataW).length = bexp := by
    intro c; simp [Circ.cxReg]
  have e1 : nD bexp m K = (decGates bexp m K).length := rfl
  have e2 : nF bexp = (flagGates bexp).length := rfl
  unfold ipL midL dataOp dataCl decC flC
  simp only [List.length_append, List.length_map, hA', hcx, List.length_cons, List.length_nil]
  omega

/-- The interpreter's gate count bounds its non-Clifford count. -/
theorem cost_ipL_le :
    ((ipL bexp m K).map Gate.cost).sum ≤ (ipL bexp m K).length := by
  have : ∀ g : Gate (IWm bexp m K), g.cost ≤ 1 := by intro g; cases g <;> simp [Gate.cost]
  calc ((ipL bexp m K).map Gate.cost).sum ≤ ((ipL bexp m K).map fun _ => 1).sum :=
        List.sum_le_sum (fun g _ => this g)
    _ = (ipL bexp m K).length := by simp

end Micro

end Graded
