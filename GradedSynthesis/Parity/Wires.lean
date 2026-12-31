import GradedSynthesis.Parity.Frame
import GradedSynthesis.Semantics.SplitLoad
import GradedSynthesis.Parity.Code

/-!
# Wires, registers and gate lists of the selected triple decoder

The decoder of Eq. (171) is stated for a *triple template*: `H` triples `c` with widths `w c`;
for each `c` and each member `(i, j)` of a square group (`i, j : Fin q`) a matrix
`F x (i, j) c ∈ 𝔽₂^{w_c × w_c}` that may depend on an outer preserved label `x`.

The gadget acts on an arbitrary wire type `ι` through an injective layout map
`f : PW Lz Lh Ls q H w → ι`; all registers are `f ∘ (constructor)`, and every disjointness fact
follows from the injectivity of `f`. Wires:

* `lx`, `ez`, `ex`, `sc` — outer label (`Lz + Lh` bits: low part, then high part), the one-hot
  indicators of its low and high parts, and the scratch wire of the split loads (construction
  with a cubic amplification step, docs/CUBIC_CONSTRUCTION.md: the low part is never decoded
  jointly with the high part);
* `ls`, `es` — selection label (`Ls` bits) and its one-hot indicators;
* `dr c d`, `dout c d` — the three destination pairs of triple `c` (`d : Fin 3`), reference and
  output halves, each `w c + w c` wires (ports `a = castAdd`, `b = natAdd`);
* `rr c k`, `ro c k` — the encoded resource `k : Enc q` of triple `c`;
* `feed c` — the feed register of triple `c`;
* `flag d` — the three routing flags; `ld` — the correction-load wire.
-/

open Matrix

namespace Graded

namespace Parity

/-- Wires of the selected triple decoder. -/
inductive PW (Lz Lh Ls q H : ℕ) (w : Fin H → ℕ) : Type
  | lx : Fin (Lz + Lh) → PW Lz Lh Ls q H w
  | ez : Bits (Fin Lz) → PW Lz Lh Ls q H w
  | ex : Bits (Fin Lh) → PW Lz Lh Ls q H w
  | sc : PW Lz Lh Ls q H w
  | ls : Fin Ls → PW Lz Lh Ls q H w
  | es : Bits (Fin Ls) → PW Lz Lh Ls q H w
  | dr : (c : Fin H) → Fin 3 → Fin (w c + w c) → PW Lz Lh Ls q H w
  | dout : (c : Fin H) → Fin 3 → Fin (w c + w c) → PW Lz Lh Ls q H w
  | rr : (c : Fin H) → Enc q → Fin (w c + w c) → PW Lz Lh Ls q H w
  | ro : (c : Fin H) → Enc q → Fin (w c + w c) → PW Lz Lh Ls q H w
  | feed : (c : Fin H) → Fin (w c + w c) → PW Lz Lh Ls q H w
  | flag : Fin 3 → PW Lz Lh Ls q H w
  | ld : PW Lz Lh Ls q H w
  deriving DecidableEq, Fintype

variable {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Registers -/

section Regs

variable (f : PW Lz Lh Ls q H w → ι)

/-- Outer label (low part first, then high part). -/
def labX : Fin (Lz + Lh) → ι := f ∘ PW.lx
/-- One-hot indicators of the low part of the outer label. -/
def indZ : Bits (Fin Lz) → ι := f ∘ PW.ez
/-- One-hot indicators of the high part of the outer label. -/
def indX : Bits (Fin Lh) → ι := f ∘ PW.ex
/-- Scratch wire of the split loads. -/
def scW : ι := f PW.sc
/-- Selection label. -/
def labS : Fin Ls → ι := f ∘ PW.ls
/-- One-hot indicators of the selection label. -/
def indS : Bits (Fin Ls) → ι := f ∘ PW.es
/-- Reference half of destination pair `d` of triple `c`. -/
def dRef (c : Fin H) (d : Fin 3) : Fin (w c + w c) → ι := f ∘ PW.dr c d
/-- Output half of destination pair `d` of triple `c`. -/
def dOut (c : Fin H) (d : Fin 3) : Fin (w c + w c) → ι := f ∘ PW.dout c d
/-- Reference half of encoded resource `k` of triple `c`. -/
def rRef (c : Fin H) (k : Enc q) : Fin (w c + w c) → ι := f ∘ PW.rr c k
/-- Output half of encoded resource `k` of triple `c`. -/
def rOut (c : Fin H) (k : Enc q) : Fin (w c + w c) → ι := f ∘ PW.ro c k
/-- Feed register of triple `c`. -/
def feedR (c : Fin H) : Fin (w c + w c) → ι := f ∘ PW.feed c
/-- Routing flag `d`. -/
def flagW (d : Fin 3) : ι := f (PW.flag d)
/-- Correction-load wire. -/
def ldW : ι := f PW.ld

end Regs

/-- Port `a` (first half) of a register of width `m + m`. -/
def portA {m : ℕ} (r : Fin (m + m) → ι) : Fin m → ι := r ∘ Fin.castAdd m

/-- Port `b` (second half) of a register of width `m + m`. -/
def portB {m : ℕ} (r : Fin (m + m) → ι) : Fin m → ι := r ∘ Fin.natAdd m

/-! ### Images of wire predicates -/

/-- The image of a set of gadget wires. -/
def img (f : PW Lz Lh Ls q H w → ι) (S : PW Lz Lh Ls q H w → Prop) : ι → Prop :=
  fun v => ∃ x, S x ∧ f x = v

section Img

variable {f : PW Lz Lh Ls q H w → ι}

omit [Fintype ι] [DecidableEq ι] in
lemma img_apply (hf : Function.Injective f) {S : PW Lz Lh Ls q H w → Prop} (x : PW Lz Lh Ls q H w) :
    img f S (f x) ↔ S x :=
  ⟨fun ⟨_, hy, hxy⟩ => hf hxy ▸ hy, fun h => ⟨x, h, rfl⟩⟩

omit [Fintype ι] [DecidableEq ι] in
lemma img_of (S : PW Lz Lh Ls q H w → Prop) (x : PW Lz Lh Ls q H w) (h : S x) : img f S (f x) :=
  ⟨x, h, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
lemma img_mono {S T : PW Lz Lh Ls q H w → Prop} (h : ∀ x, S x → T x) :
    ∀ v, img f S v → img f T v := fun _ ⟨x, hx, hv⟩ => ⟨x, h x hx, hv⟩

omit [Fintype ι] [DecidableEq ι] in
lemma img_disjoint (hf : Function.Injective f) {S T : PW Lz Lh Ls q H w → Prop}
    (h : ∀ x, S x → ¬T x) : ∀ v, img f S v → ¬img f T v := by
  rintro v ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rw [hf hxy] at hy
  exact h x hx hy

omit [Fintype ι] [DecidableEq ι] in
/-- Strings agreeing off `img f S` agree on every gadget wire outside `S`. -/
lemma agree_of_img (hf : Function.Injective f) {S : PW Lz Lh Ls q H w → Prop} {z z' : Bits ι}
    (h : ∀ v, ¬img f S v → z v = z' v) (x : PW Lz Lh Ls q H w) (hx : ¬S x) : z (f x) = z' (f x) :=
  h (f x) (by rwa [img_apply hf])

end Img

/-! ### Wire classes -/

/-- Wires of the encoded resource `(c, k)`. -/
def isRes (c : Fin H) (k : Enc q) : PW Lz Lh Ls q H w → Prop
  | .rr c' k' _ => c' = c ∧ k' = k
  | .ro c' k' _ => c' = c ∧ k' = k
  | _ => False

/-- Wires of the encoded resources listed in `l`. -/
def isResIn (l : List (Fin H × Enc q)) : PW Lz Lh Ls q H w → Prop
  | .rr c k _ => (c, k) ∈ l
  | .ro c k _ => (c, k) ∈ l
  | _ => False

/-- Wires of all encoded resources. -/
def isAnyRes : PW Lz Lh Ls q H w → Prop
  | .rr _ _ _ => True
  | .ro _ _ _ => True
  | _ => False

/-- Wires of the destination pairs. -/
def isDest : PW Lz Lh Ls q H w → Prop
  | .dr _ _ _ => True
  | .dout _ _ _ => True
  | _ => False

/-- Wires touched by the routing of triple `c`. -/
def isRoute (c : Fin H) : PW Lz Lh Ls q H w → Prop
  | .es _ => True
  | .flag _ => True
  | .dout c' _ _ => c' = c
  | .feed c' _ => c' = c
  | _ => False

/-- Wires that are zero on the input (everything except labels and indicators). -/
def isTmp : PW Lz Lh Ls q H w → Prop
  | .lx _ => False
  | .ez _ => False
  | .ex _ => False
  | .ls _ => False
  | .es _ => False
  | _ => True

/-- Wires that are zero while the destination pairs are live. -/
def isTmpR : PW Lz Lh Ls q H w → Prop
  | .rr _ _ _ => True
  | .ro _ _ _ => True
  | .feed _ _ => True
  | .flag _ => True
  | .ld => True
  | .sc => True
  | _ => False

/-! ### Support predicates -/

section Preds

variable (f : PW Lz Lh Ls q H w → ι)

/-- The indicators hold the one-hot encodings of both labels (the outer label in split form). -/
def GoodLab (z : Bits ι) : Prop :=
  ((∀ c, z (indZ f c) = decide (loB (z ∘ labX f) = c)) ∧
    ∀ a, z (indX f a) = decide (hiB (z ∘ labX f) = a)) ∧
  (∀ a, z (indS f a) = decide (z ∘ labS f = a))

/-- Input support: good indicators, all other gadget wires zero. -/
def Clean (z : Bits ι) : Prop := GoodLab f z ∧ ∀ x, isTmp x → z (f x) = false

/-- Support after the destination pairs are prepared. -/
def CleanR (z : Bits ι) : Prop := GoodLab f z ∧ ∀ x, isTmpR x → z (f x) = false

/-- Support required by one decoder step on resource `(c, k)`. -/
def StepClean (c : Fin H) (k : Enc q) (z : Bits ι) : Prop :=
  GoodSp (labX f) (indZ f) (indX f) (scW f) (ldW f) z ∧ (∀ a, z (indS f a) = decide (z ∘ labS f = a)) ∧
    (∀ d, z (flagW f d) = false) ∧ (∀ i, z (feedR f c i) = false) ∧
    (∀ i, z (rRef f c k i) = false) ∧ (∀ i, z (rOut f c k i) = false)

omit [Fintype ι] [DecidableEq ι] in
lemma Clean.cleanR {z : Bits ι} (h : Clean f z) : CleanR f z :=
  ⟨h.1, fun x hx => h.2 x (by cases x <;> simp_all [isTmpR, isTmp])⟩

omit [Fintype ι] [DecidableEq ι] in
lemma CleanR.stepClean {z : Bits ι} (h : CleanR f z) (c : Fin H) (k : Enc q) :
    StepClean f c k z :=
  ⟨⟨⟨h.1.1.1, h.1.1.2, h.2 PW.sc trivial⟩, h.2 PW.ld trivial⟩, h.1.2,
    fun d => h.2 (PW.flag d) trivial,
    fun i => h.2 (PW.feed c i) trivial, fun i => h.2 (PW.rr c k i) trivial,
    fun i => h.2 (PW.ro c k i) trivial⟩

end Preds

/-! ### Data and phases -/

/-- The coefficient data of a triple template: matrix `F x (i, j) c` of triple `c` for the
member `(i, j)` at outer label `x`. -/
abbrev TData (Lx q H : ℕ) (w : Fin H → ℕ) :=
  Bits (Fin Lx) → Fin q × Fin q → (c : Fin H) → Matrix (Fin (w c)) (Fin (w c)) (ZMod 2)

/-- The matrix of the encoded resource `(c, k)` at outer label `x`. -/
def encF (F : TData (Lz + Lh) q H w) (x : Bits (Fin (Lz + Lh))) (c : Fin H) (k : Enc q) :
    Matrix (Fin (w c)) (Fin (w c)) (ZMod 2) :=
  encVal (fun p => F x p c) k

@[simp] lemma encF_member (F : TData (Lz + Lh) q H w) (x : Bits (Fin (Lz + Lh))) (c : Fin H)
    (p : Fin q × Fin q) : encF F x c (.inl p) = F x p c := rfl

@[simp] lemma encF_row (F : TData (Lz + Lh) q H w) (x : Bits (Fin (Lz + Lh))) (c : Fin H) (i : Fin q) :
    encF F x c (.inr (.inl i)) = ∑ j, F x (i, j) c := rfl

@[simp] lemma encF_col (F : TData (Lz + Lh) q H w) (x : Bits (Fin (Lz + Lh))) (c : Fin H) (j : Fin q) :
    encF F x c (.inr (.inr j)) = ∑ i, F x (i, j) c := rfl

/-- The quadratic form of the encoded module on the register `(a, b)`. -/
def encQ (F : TData (Lz + Lh) q H w) (c : Fin H) (k : Enc q) :
    Bits (Fin (Lz + Lh)) → Matrix (Fin (w c + w c)) (Fin (w c + w c)) (ZMod 2) :=
  fun x => blockQ (encF F x c k)

/-- A diagonal sign operator. -/
noncomputable def phOp (θ : Bits ι → ZMod 2) : Op ι := mono id fun z => sgn (θ z)

lemma phOp_add (θ θ' : Bits ι → ZMod 2) :
    phOp (fun z => θ z + θ' z) = phOp θ * phOp θ' := by
  unfold phOp
  rw [mono_mul_mono]
  congr 1
  funext z
  simp [sgn_add]

lemma phOp_comm (θ θ' : Bits ι → ZMod 2) : phOp θ * phOp θ' = phOp θ' * phOp θ := by
  rw [← phOp_add, ← phOp_add]
  congr 1
  funext z
  ring

omit [DecidableEq ι] in
lemma phOp_zero : phOp (fun _ : Bits ι => (0 : ZMod 2)) = 1 := by
  unfold phOp
  simp only [sgn_zero]
  exact mono_id_one

/-- The phase written on the destinations by the step on resource `(c, k)`: if the
selected recovery set `d` uses `k`, the module of `k` on destination `d`. -/
def destPh (f : PW Lz Lh Ls q H w → ι) (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (c : Fin H) (k : Enc q) (z : Bits ι) : ZMod 2 :=
  ∑ d : Fin 3, if dest (sel (z ∘ labS f)) k = some d then
    Circ.zbil (encF F (z ∘ labX f) c k) (z ∘ portA (dOut f c d)) (z ∘ portB (dOut f c d))
  else 0

/-! ### Gate lists -/

section Gates

variable (f : PW Lz Lh Ls q H w → ι)

/-- Bell-pair preparation on `(r, o)`: Hadamards on `r`, CNOTs `r → o`. -/
def bellPair {m : ℕ} (r o : Fin m → ι) : List (Gate ι) := Circ.hReg r ++ Circ.cxReg r o

/-- Bell pairs of the encoded resource `(c, k)`. -/
def encBell (c : Fin H) (k : Enc q) : List (Gate ι) := bellPair (rRef f c k) (rOut f c k)

/-- Bell pairs of all destination pairs. -/
def destBell : List (Gate ι) :=
  (List.finRange H).flatMap fun c => (List.finRange 3).flatMap fun d =>
    bellPair (dRef f c d) (dOut f c d)

/-- Controlled CNOT layer `tgt i ^= ctl ∧ src i` (one Toffoli per wire). -/
def ccxReg {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) : List (Gate ι) :=
  ((List.finRange m).map fun i => (ctl, src i, tgt i)).map Circ.tofOf

/-- Load the routing flag `d` of resource `k` from the selection indicators (CNOTs). -/
def flagLoad (sel : Bits (Fin Ls) → Fin q × Fin q) (k : Enc q) (d : Fin 3) : List (Gate ι) :=
  Circ.parityLoad (indS f) (fun s => decide (dest (sel s) k = some d)) (flagW f d)

/-- Routing for resource `(c, k)`: load the three flags, then copy (controlled by the flags)
the output half of the selected destination into the zero feed register. -/
def routeGates (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    List (Gate ι) :=
  flagLoad f sel k 0 ++ flagLoad f sel k 1 ++ flagLoad f sel k 2 ++
    (ccxReg (flagW f 0) (dOut f c 0) (feedR f c) ++ ccxReg (flagW f 1) (dOut f c 1) (feedR f c) ++
      ccxReg (flagW f 2) (dOut f c 2) (feedR f c))

/-- One decoder step: route, teleport the feed register through the encoded resource `(c, k)`
with the selected exact corrections (split loads from the outer-label indicators), unroute. -/
noncomputable def stepCirc (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (c : Fin H) (k : Enc q) : Circ ι :=
  (Circ.ofList (routeGates f sel c k)).seq
    ((Circ.teleport (feedR f c) (rRef f c k) (rOut f c k)
        (Circ.selCorrS (indZ f) (indX f) (scW f) (ldW f) (rOut f c k) (encQ F c k))).seq
      (Circ.ofList (routeGates f sel c k).reverse))

end Gates

/-! ### Elementary facts about the gate lists -/

section GateFacts

variable {f : PW Lz Lh Ls q H w → ι}

lemma routeGates_classical (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    ∀ g ∈ routeGates f sel c k, Circ.Classical g := by
  intro g hg
  simp only [routeGates, ccxReg, flagLoad, List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | ((hg | hg) | hg))
  all_goals first
    | exact Circ.parityLoad_classical _ _ _ g hg
    | exact Circ.xorLayer_classical _ g hg

lemma frame_bellPair {m : ℕ} (r o : Fin m → ι) :
    Circ.Frame (bellPair r o) (fun v => (∃ i, r i = v) ∨ ∃ i, o i = v) :=
  Circ.Frame.append ((frame_hReg r).mono fun _ h => Or.inl h) (frame_cxReg r o)

lemma frame_encBell (c : Fin H) (k : Enc q) :
    Circ.Frame (encBell f c k) (img f (isRes c k)) := by
  refine (frame_bellPair _ _).mono ?_
  rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact img_of _ (PW.rr c k i) ⟨rfl, rfl⟩
  · exact img_of _ (PW.ro c k i) ⟨rfl, rfl⟩

lemma frame_destBell : Circ.Frame (destBell f) (img f isDest) := by
  apply frame_flatMap
  intro c _
  apply frame_flatMap
  intro d _
  refine (frame_bellPair _ _).mono ?_
  rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact img_of _ (PW.dr c d i) trivial
  · exact img_of _ (PW.dout c d i) trivial

omit [Fintype ι] [DecidableEq ι] in
lemma frame_ccxReg {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) :
    Circ.Frame (ccxReg ctl src tgt) (fun v => v = ctl ∨ (∃ i, src i = v) ∨ ∃ i, tgt i = v) := by
  intro g hg x hx
  simp only [ccxReg, List.map_map, List.mem_map, List.mem_finRange, true_and,
    Function.comp_apply] at hg
  obtain ⟨i, rfl⟩ := hg
  simp only [Circ.tofOf, Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)

lemma frame_routeGates (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    Circ.Frame (routeGates f sel c k) (img f (isRoute c)) := by
  have hl : ∀ d : Fin 3, Circ.Frame (flagLoad f sel k d) (img f (isRoute c)) := by
    intro d
    refine (frame_parityLoad _ _ _).mono ?_
    rintro v (⟨a, rfl⟩ | rfl)
    · exact img_of _ (PW.es a) trivial
    · exact img_of _ (PW.flag d) trivial
  have hc : ∀ d : Fin 3, Circ.Frame (ccxReg (flagW f d) (dOut f c d) (feedR f c))
      (img f (isRoute c)) := by
    intro d
    refine (frame_ccxReg _ _ _).mono ?_
    rintro v (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact img_of _ (PW.flag d) trivial
    · exact img_of _ (PW.dout c d i) rfl
    · exact img_of _ (PW.feed c i) rfl
  unfold routeGates
  exact (((hl 0).append (hl 1)).append (hl 2)).append (((hc 0).append (hc 1)).append (hc 2))

omit [Fintype ι] [DecidableEq ι] in
lemma cost_ccxReg {m : ℕ} (ctl : ι) (src tgt : Fin m → ι) :
    ((ccxReg ctl src tgt).map Gate.cost).sum = m := by
  simp only [ccxReg, List.map_map]
  have : (Gate.cost ∘ Circ.tofOf ∘ fun i : Fin m => (ctl, src i, tgt i)) = fun _ => 1 := by
    funext i; rfl
  rw [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_one]

lemma cost_routeGates (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    ((routeGates f sel c k).map Gate.cost).sum = 6 * w c := by
  simp only [routeGates, flagLoad, List.map_append, List.sum_append, Circ.cost_parityLoad,
    cost_ccxReg]
  ring

end GateFacts

end Parity

end Graded
