import GradedSynthesis.Supply.Decoded

/-!
# Classical circuits around a measured circuit, and operators they commute with

* `Supply.comm_classical_of_inv`: a classical gate list commutes with an operator whose entries are
  invariant under its action on both indices.
* `Supply.inv_of_local`: such invariance holds for a gate list that changes only the wires `T`, as
  a function of the wires `S ∪ T` (its frame), and an operator that is the identity off a set `U`
  disjoint from `S ∪ T`, with a kernel that does not read `T`. This covers erasing indicators that
  were decoded from a label, past an operator that reads the label but not the indicators.
* `Supply.inv_mul`: products of invariant operators are invariant.
* `Supply.liftOp_selOp_eq`: a placed selected leaf operator has this form, with `U` the placed leaf
  data and a kernel reading only the placed label, addresses, modes and leaf data.
* `Supply.records_around`: a classical gate list before a measured circuit and its reversal after
  it, for a circuit with a pending input operator and an output operator that commute with them;
  the records are unchanged.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity

section Inv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A classical gate list commutes with an operator invariant under its action.** -/
lemma comm_classical_of_inv {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g) {X : Op ι}
    (hX : ∀ y x, X (Circ.listFn gs y) (Circ.listFn gs x) = X y x) :
    Circ.listOp gs * X = X * Circ.listOp gs := by
  rw [Circ.listOp_classical _ hcl]
  ext y x
  rw [mono_mul_apply, mul_mono_apply]
  have hy : y = Circ.listFn gs (Circ.listFn gs.reverse y) := by
    have := Circ.listFn_reverse_apply gs.reverse y
    rw [List.reverse_reverse] at this
    exact this.symm
  rw [Finset.sum_eq_single (Circ.listFn gs.reverse y)]
  · rw [if_pos hy, one_mul, mul_one]
    conv_rhs => rw [hy]
    exact (hX _ _).symm
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h, Circ.listFn_reverse_apply]
  · simp

/-- **Invariance of an operator that is the identity off `U` with a kernel not reading `T`**,
under a gate list with frame `S ∪ T` that changes only `T`, for `S ∪ T` disjoint from `U`. -/
lemma inv_of_local {gs : List (Gate ι)} {S T U : ι → Prop} [DecidablePred U]
    (hfr : Circ.Frame gs (fun v => S v ∨ T v))
    (hT : ∀ z v, ¬ T v → Circ.listFn gs z v = z v)
    (hSU : ∀ v, S v → ¬ U v) (hTU : ∀ v, T v → ¬ U v)
    {X : Op ι} {B : Bits ι → Bits ι → ℂ}
    (hX : ∀ y x, X y x = if (∀ v, ¬ U v → y v = x v) then B y x else 0)
    (hB : ∀ y x y' x', (∀ v, ¬ T v → y v = y' v) → (∀ v, ¬ T v → x v = x' v) →
      B y x = B y' x') :
    ∀ y x, X (Circ.listFn gs y) (Circ.listFn gs x) = X y x := by
  classical
  intro y x
  rw [hX, hX, hB (Circ.listFn gs y) (Circ.listFn gs x) y x (fun v hv => hT y v hv)
    (fun v hv => hT x v hv)]
  congr 1
  apply propext
  constructor
  · intro h v hv
    -- the input `x'` equal to `y` on `U` and to `x` off `U` has the same image as `y`
    set x' : Bits ι := fun v => if U v then y v else x v with hx'
    have hloc : ∀ v, T v → Circ.listFn gs x' v = Circ.listFn gs x v := fun v hTv =>
      Circ.listFn_congr_of_frame hfr x' x (fun w hw => by
        rcases hw with hw | hw
        · simp only [hx', if_neg (hSU w hw)]
        · simp only [hx', if_neg (hTU w hw)]) v (Or.inr hTv)
    have hsame : Circ.listFn gs x' = Circ.listFn gs y := by
      funext w
      by_cases hTw : T w
      · rw [hloc w hTw]
        exact (h w (hTU w hTw)).symm
      · rw [hT x' w hTw, hT y w hTw]
        by_cases hUw : U w
        · simp only [hx', if_pos hUw]
        · simp only [hx', if_neg hUw]
          rw [← hT x w hTw, ← hT y w hTw]
          exact (h w hUw).symm
    have hinj : x' = y := by
      have := congrArg (Circ.listFn gs.reverse) hsame
      rwa [Circ.listFn_reverse_apply, Circ.listFn_reverse_apply] at this
    have := congrFun hinj v
    simp only [hx', if_neg hv] at this
    exact this.symm
  · intro h v hv
    by_cases hTv : T v
    · exact Circ.listFn_congr_of_frame hfr y x (fun w hw => by
        rcases hw with hw | hw
        · exact h w (hSU w hw)
        · exact h w (hTU w hw)) v (Or.inr hTv)
    · rw [hT y v hTv, hT x v hTv]
      exact h v hv

/-- Products of operators invariant under a classical gate list are invariant. -/
lemma inv_mul {gs : List (Gate ι)} {X Y : Op ι}
    (hX : ∀ y x, X (Circ.listFn gs y) (Circ.listFn gs x) = X y x)
    (hY : ∀ y x, Y (Circ.listFn gs y) (Circ.listFn gs x) = Y y x) :
    ∀ y x, (X * Y) (Circ.listFn gs y) (Circ.listFn gs x) = (X * Y) y x := by
  intro y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hbij : Function.Bijective (Circ.listFn gs) := by
    refine ⟨fun a b h => ?_, fun a => ⟨Circ.listFn gs.reverse a, ?_⟩⟩
    · have := congrArg (Circ.listFn gs.reverse) h
      rwa [Circ.listFn_reverse_apply, Circ.listFn_reverse_apply] at this
    · have := Circ.listFn_reverse_apply gs.reverse a
      rw [List.reverse_reverse] at this
      exact this
  rw [← (Equiv.ofBijective _ hbij).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.ofBijective_apply]
  rw [hX, hY]

end Inv

/-! ### The placed selected leaf operator -/

section Sel

open SelLeaf

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {bexp m K L ah al : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- The kernel of the placed selected leaf operator. -/
noncomputable def selKer (φ : SW bexp m K L ah al C → κ)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (y x : Bits κ) : ℂ :=
  modeOp (V (f (x ∘ φ ∘ (SelLeaf.W false).lab) (x ∘ φ ∘ (SelLeaf.W false).hi)
    (x ∘ φ ∘ (SelLeaf.W false).lo))) (x ∘ φ ∘ modeW) (y ∘ φ ∘ qW) (x ∘ φ ∘ qW)

/-- **The placed selected leaf operator is the identity off the placed leaf data**, with the
kernel `selKer`. -/
lemma liftOp_selOp_eq {φ : SW bexp m K L ah al C → κ} (hφ : Function.Injective φ)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (V : Bits (Fin K) → Op (Micro.QL bexp m)) (y x : Bits κ) :
    liftOp φ (selOp L ah al C f V : Op (SW bexp m K L ah al C)) y x =
      if (∀ v, ¬ (∃ q, φ (qW q) = v) → y v = x v) then selKer φ f V y x else 0 := by
  rw [liftOp_apply hφ]
  unfold selOp selKer
  simp only [Matrix.of_apply]
  by_cases h : ∀ v, ¬ (∃ q, φ (qW q) = v) → y v = x v
  · rw [if_pos h]
    have h1 : AgreeOff φ y x := fun v hv => h v fun ⟨q, hq⟩ => hv ⟨_, hq⟩
    have h2 : AgreeOff qW (y ∘ φ) (x ∘ φ) := fun a ha =>
      h (φ a) fun ⟨q, hq⟩ => ha ⟨q, hφ hq⟩
    rw [if_pos h1, if_pos h2]
    rfl
  · rw [if_neg h]
    by_cases h1 : AgreeOff φ y x
    · rw [if_pos h1, if_neg]
      intro h2
      apply h
      intro v hv
      by_cases hr : ∃ a, φ a = v
      · obtain ⟨a, rfl⟩ := hr
        exact h2 a fun ⟨q, hq⟩ => hv ⟨q, by rw [hq]⟩
      · exact h1 v hr
    · rw [if_neg h1]

end Sel

/-! ### Classical circuits around a measured circuit -/

section Wrap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A classical gate list before a measured circuit and its reversal after it.** If the circuit
has the records `γ` from `Pin E` to `Out E` for every input `E` whose rows satisfy `Cond`, the gate
list commutes with `Pin`, its reversal with `Out`, and the gate list takes rows satisfying `Cond₀`
to rows satisfying `Cond`, then the composite has the same records from `Pin E₀` to `Out E₀` for
every input `E₀` whose rows satisfy `Cond₀`. -/
theorem records_around {gs : List (Gate ι)} (hcl : ∀ g ∈ gs, Circ.Classical g) (c : Circ ι)
    {Pin Out : Op ι} {Cond Cond₀ : Bits ι → Prop} {γ : List ℝ} {Kc : Type*} [Fintype Kc]
    [DecidableEq Kc]
    (hPin : Circ.listOp gs * Pin = Pin * Circ.listOp gs)
    (hOut : Circ.listOp gs.reverse * Out = Out * Circ.listOp gs.reverse)
    (hCond : ∀ z, Cond₀ z → Cond (Circ.listFn gs z))
    (hrec : ∀ E : Matrix (Bits ι) Kc ℂ, (∀ z k, E z k ≠ 0 → Cond z) →
      RecordsAre c (Pin * E) (Out * E) 1 γ)
    {E₀ : Matrix (Bits ι) Kc ℂ} (hE : ∀ z k, E₀ z k ≠ 0 → Cond₀ z) :
    RecordsAre ((Circ.ofList gs).seq (c.seq (Circ.ofList gs.reverse))) (Pin * E₀) (Out * E₀) 1
      γ := by
  have hE' : ∀ z k, (Circ.listOp gs * E₀) z k ≠ 0 → Cond z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl hz
    exact hCond z₀ (hE z₀ k hz₀)
  have h1 := RecordsAre.seq_ofList (gs := gs.reverse) (hrec _ hE')
  have hin : Pin * (Circ.listOp gs * E₀) = Circ.listOp gs * (Pin * E₀) := by
    rw [← Matrix.mul_assoc, ← hPin, Matrix.mul_assoc]
  have h2 := RecordsAre.ofList_seq (gs := gs) (h1.congr_in hin)
  refine h2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hOut, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Circ.listOp gs.reverse), listOp_rev_mul_self hcl, Matrix.one_mul]

end Wrap

end Supply

end Graded
