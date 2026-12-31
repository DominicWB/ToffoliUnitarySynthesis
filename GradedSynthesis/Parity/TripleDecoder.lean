import GradedSynthesis.Parity.Step

/-!
# Eq. (170) (selected triple decoder), for a triple template

Data (`TData`): `H` triples with widths `w c`, and for each triple `c`, each member `(i, j)` of a
`q × q` group and each outer label `x` a matrix `F x (i, j) c ∈ 𝔽₂^{w_c × w_c}`. The selection
`sel s ∈ Fin q × Fin q` is a function of the selection label `s`.

* Input (`encMod * listOp allBell * E₀`): for every triple the `q² + 2q` encoded Choi resources
  of `F x (i, j) c`, `R_i = Σ_j F x (i, j) c`, `C_j = Σ_i F x (i, j) c` (Bell pairs, then the
  modules selected by `x` on the output halves), and three destination pairs per triple in the
  identity Choi state (plain Bell pairs).
* Output (`destMod * listOp destBell * E₀`): each of the three destination pairs of every triple
  carries the Choi resource of `F x (sel s) c`, coherently in the labels `x, s`.
* `tripleDecoder_records`: every record has the same amplitude (`decWeights`, independent of
  the labels and of the input; `decWeights_weights`, `decWeights_eq`), all encoded registers,
  the feed registers, flags and the load wire return to zero.
* `tcount_tripleDecoder`: `(q² + 2q) Σ_c (12 w_c + (2 w_c + 1) 2^{Lz+1})` non-Clifford gates
  (routing, and the split loads of the corrections).

The circuit processes the encoded resources in the order `resList`: route the selected
destination (or nothing) into the feed register, teleport it through the resource with exact
selected corrections, unroute (`Parity/Step.lean`).
-/

open Matrix

namespace Graded

namespace Parity

variable {Lz Lh Ls q H : ℕ} {w : Fin H → ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The processing order -/

/-- All encoded resources in processing order: triple by triple, in the order `encList`. -/
def resList (q H : ℕ) : List (Fin H × Enc q) :=
  (List.finRange H).flatMap fun c => (encList q).map fun k => (c, k)

lemma mem_resList (p : Fin H × Enc q) : p ∈ resList q H := by
  obtain ⟨c, k⟩ := p
  simp only [resList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨c, k, mem_encList k, rfl⟩

lemma nodup_resList (q H : ℕ) : (resList q H).Nodup := by
  unfold resList
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => (nodup_encList q).map fun a b h => by simpa using h, ?_⟩
  exact (List.nodup_finRange H).pairwise_of_forall_ne fun a _ b _ hab => by
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨k, -, rfl⟩ := hx
    obtain ⟨k', -, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

lemma sum_resList {M : Type*} [AddCommMonoid M] (g : Fin H × Enc q → M) :
    ((resList q H).map g).sum = ∑ c, ∑ k, g (c, k) := by
  rw [sum_list_eq_univ _ (nodup_resList q H) mem_resList, Fintype.sum_prod_type]

/-! ### Bell preparation, phases and the circuit -/

/-- Bell preparation of the encoded resources in the list `l`. -/
def bellL (f : PW Lz Lh Ls q H w → ι) (l : List (Fin H × Enc q)) : List (Gate ι) :=
  l.flatMap fun p => encBell f p.1 p.2

/-- The phase of the encoded module `(c, k)` on its output half. -/
def encPh (f : PW Lz Lh Ls q H w → ι) (F : TData (Lz + Lh) q H w) (p : Fin H × Enc q) (z : Bits ι) :
    ZMod 2 :=
  zquad (encQ F p.1 p.2 (z ∘ labX f)) (z ∘ rOut f p.1 p.2)

/-- Phases of the encoded modules in `l`. -/
def encSum (f : PW Lz Lh Ls q H w → ι) (F : TData (Lz + Lh) q H w) (l : List (Fin H × Enc q))
    (z : Bits ι) : ZMod 2 :=
  (l.map fun p => encPh f F p z).sum

/-- Phases written on the destinations by the steps in `l`. -/
def destSum (f : PW Lz Lh Ls q H w → ι) (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (l : List (Fin H × Enc q)) (z : Bits ι) : ZMod 2 :=
  (l.map fun p => destPh f F sel p.1 p.2 z).sum

/-- Sequential composition of a list of circuits. -/
def seqAll : List (Circ ι) → Circ ι
  | [] => .stop
  | c :: cs => c.seq (seqAll cs)

/-- The steps for the resources in `l`, in order. -/
noncomputable def runCirc (f : PW Lz Lh Ls q H w → ι) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) (l : List (Fin H × Enc q)) : Circ ι :=
  seqAll (l.map fun p => stepCirc f F sel p.1 p.2)

/-- Record weights of a sequence of teleportations of widths `ms`. -/
noncomputable def wts : List ℕ → List ℝ
  | [] => [1]
  | m :: ms => (teleWeights m).flatMap fun g => (wts ms).map (· * g)

lemma wts_weights : ∀ ms : List ℕ, Weights (wts ms) 1
  | [] => by simpa [wts] using Weights.single (g := (1 : ℝ)) zero_le_one
  | m :: ms => by
    have := (teleWeights_weights m).flatMap (wts_weights ms)
    rwa [one_mul] at this

lemma mem_teleWeights {m : ℕ} {g : ℝ} (hg : g ∈ teleWeights m) : g = (1 / 2 : ℝ) ^ m := by
  simp only [teleWeights, List.mem_flatMap, List.mem_singleton] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

/-- All records of a sequence of teleportations have the same amplitude. -/
lemma mem_wts : ∀ (ms : List ℕ) (g : ℝ), g ∈ wts ms → g = (1 / 2 : ℝ) ^ ms.sum
  | [], g, hg => by simpa [wts] using hg
  | m :: ms, g, hg => by
    simp only [wts, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hg
    rw [mem_wts ms g₂ hg₂, mem_teleWeights hg₁, List.sum_cons, pow_add, mul_comm]

/-! ### Independence and support facts -/

section Facts

variable {f : PW Lz Lh Ls q H w → ι}

lemma frame_bellL (l : List (Fin H × Enc q)) :
    Circ.Frame (bellL f l) (img f (isResIn l)) := by
  apply frame_flatMap
  intro p hp
  refine (frame_encBell p.1 p.2).mono (img_mono ?_)
  intro x hx
  cases x with
  | rr c k i => simp only [isRes] at hx; obtain ⟨rfl, rfl⟩ := hx; exact hp
  | ro c k i => simp only [isRes] at hx; obtain ⟨rfl, rfl⟩ := hx; exact hp
  | _ => exact hx.elim

omit [Fintype ι] [DecidableEq ι] in
lemma indep_encSum (hf : Function.Injective f) (F : TData (Lz + Lh) q H w) (c : Fin H) (k : Enc q)
    (l : List (Fin H × Enc q)) (hl : (c, k) ∉ l) :
    Indep (img f (isRes c k)) (encSum f F l) := by
  intro z z' h
  unfold encSum
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpk : ¬(p.1 = c ∧ p.2 = k) := fun ⟨h1, h2⟩ => hl (by rw [← h1, ← h2]; exact hp)
  have e1 : z ∘ labX f = z' ∘ labX f :=
    funext fun i => agree_of_img hf h (PW.lx i) (by simp [isRes])
  have e2 : z ∘ rOut f p.1 p.2 = z' ∘ rOut f p.1 p.2 :=
    funext fun i => agree_of_img hf h (PW.ro p.1 p.2 i) (by simpa [isRes] using hpk)
  simp only [encPh, e1, e2]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_destPh (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) (c : Fin H) (k : Enc q) :
    Indep (img f isAnyRes) (destPh f F sel c k) := by
  intro z z' h
  have e1 : z ∘ labX f = z' ∘ labX f :=
    funext fun i => agree_of_img hf h (PW.lx i) (by simp [isAnyRes])
  have e2 : z ∘ labS f = z' ∘ labS f :=
    funext fun i => agree_of_img hf h (PW.ls i) (by simp [isAnyRes])
  have e3 : ∀ d, z ∘ portA (dOut f c d) = z' ∘ portA (dOut f c d) := fun d =>
    funext fun i => agree_of_img hf h (PW.dout c d (Fin.castAdd (w c) i)) (by simp [isAnyRes])
  have e4 : ∀ d, z ∘ portB (dOut f c d) = z' ∘ portB (dOut f c d) := fun d =>
    funext fun i => agree_of_img hf h (PW.dout c d (Fin.natAdd (w c) i)) (by simp [isAnyRes])
  simp only [destPh, e1, e2, e3, e4]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_stepClean (hf : Function.Injective f) (c : Fin H) (k : Enc q)
    (l : List (Fin H × Enc q)) (hl : (c, k) ∉ l) :
    Indep (img f (isResIn l)) (StepClean f c k) := by
  intro z z' h
  have e1 : ∀ a, z (indX f a) = z' (indX f a) :=
    fun a => agree_of_img hf h (PW.ex a) (by simp [isResIn])
  have e2 : z ∘ labX f = z' ∘ labX f :=
    funext fun i => agree_of_img hf h (PW.lx i) (by simp [isResIn])
  have e3 : z (ldW f) = z' (ldW f) := agree_of_img hf h PW.ld (by simp [isResIn])
  have e3' : ∀ c, z (indZ f c) = z' (indZ f c) :=
    fun c => agree_of_img hf h (PW.ez c) (by simp [isResIn])
  have e3'' : z (scW f) = z' (scW f) := agree_of_img hf h PW.sc (by simp [isResIn])
  have e4 : ∀ a, z (indS f a) = z' (indS f a) :=
    fun a => agree_of_img hf h (PW.es a) (by simp [isResIn])
  have e5 : z ∘ labS f = z' ∘ labS f :=
    funext fun i => agree_of_img hf h (PW.ls i) (by simp [isResIn])
  have e6 : ∀ d, z (flagW f d) = z' (flagW f d) :=
    fun d => agree_of_img hf h (PW.flag d) (by simp [isResIn])
  have e7 : ∀ i, z (feedR f c i) = z' (feedR f c i) :=
    fun i => agree_of_img hf h (PW.feed c i) (by simp [isResIn])
  have e8 : ∀ i, z (rRef f c k i) = z' (rRef f c k i) :=
    fun i => agree_of_img hf h (PW.rr c k i) (by simpa [isResIn] using hl)
  have e9 : ∀ i, z (rOut f c k i) = z' (rOut f c k i) :=
    fun i => agree_of_img hf h (PW.ro c k i) (by simpa [isResIn] using hl)
  simp only [StepClean, GoodSp, GoodLd, e1, e2, e3, e3', e3'', e4, e5, e6, e7, e8, e9]

omit [Fintype ι] [DecidableEq ι] in
lemma indep_cleanR (hf : Function.Injective f) : Indep (img f isDest) (CleanR f) := by
  intro z z' h
  have e1 : ∀ a, z (indX f a) = z' (indX f a) :=
    fun a => agree_of_img hf h (PW.ex a) (by simp [isDest])
  have e2 : z ∘ labX f = z' ∘ labX f :=
    funext fun i => agree_of_img hf h (PW.lx i) (by simp [isDest])
  have e3 : ∀ c, z (indZ f c) = z' (indZ f c) :=
    fun c => agree_of_img hf h (PW.ez c) (by simp [isDest])
  have e4 : ∀ a, z (indS f a) = z' (indS f a) :=
    fun a => agree_of_img hf h (PW.es a) (by simp [isDest])
  have e5 : z ∘ labS f = z' ∘ labS f :=
    funext fun i => agree_of_img hf h (PW.ls i) (by simp [isDest])
  have e6 : ∀ x, isTmpR x → z (f x) = z' (f x) :=
    fun x hx => agree_of_img hf h x (by cases x <;> simp_all [isTmpR, isDest])
  have hG : GoodLab f z = GoodLab f z' := by simp only [GoodLab, e1, e2, e3, e4, e5]
  have hT : (∀ x, isTmpR x → z (f x) = false) = (∀ x, isTmpR x → z' (f x) = false) :=
    propext ⟨fun H x hx => by rw [← e6 x hx]; exact H x hx,
      fun H x hx => by rw [e6 x hx]; exact H x hx⟩
  show (GoodLab f z ∧ _) = (GoodLab f z' ∧ _)
  rw [hG, hT]

end Facts

/-! ### The induction over the resources -/

/-- **The decoder run.** Processing the resources of the duplicate-free list `l`, starting with
their encoded resources prepared and an accumulated destination phase `θ`, consumes the
resources and adds their destination phases. -/
theorem run_records {f : PW Lz Lh Ls q H w → ι} (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (Z : Matrix (Bits ι) K ℂ) (hZ : ∀ z j, Z z j ≠ 0 → CleanR f z)
    (l : List (Fin H × Enc q)) (hl : l.Nodup) (θ : Bits ι → ZMod 2)
    (hθ : Indep (img f isAnyRes) θ) :
    RecordsAre (runCirc f F sel l)
      (phOp (encSum f F l) * phOp θ * Circ.listOp (bellL f l.reverse) * Z)
      (phOp (fun z => θ z + destSum f F sel l z) * Z) 1
      (wts (l.map fun p => w p.1 + w p.1)) := by
  induction l generalizing θ with
  | nil =>
    have h1 : encSum f F [] = fun _ => 0 := by funext z; simp [encSum]
    have h2 : (fun z => θ z + destSum f F sel [] z) = θ := by funext z; simp [destSum]
    show RecordsAre Circ.stop _ _ 1 [1]
    rw [RecordsAre.stop_iff, h1, h2, phOp_zero]
    simp [bellL, Circ.listOp]
  | cons p l ih =>
    obtain ⟨c, k⟩ := p
    have hnot : (c, k) ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    -- the remaining input after the step's resource
    set Y := phOp (encSum f F l) * phOp θ * Circ.listOp (bellL f l.reverse) * Z with hYdef
    have hYs : ∀ z j, Y z j ≠ 0 → StepClean f c k z := by
      have hZs : ∀ z j, Z z j ≠ 0 → StepClean f c k z := fun z j h => (hZ z j h).stepClean f c k
      have hB : ∀ z j, (Circ.listOp (bellL f l.reverse) * Z) z j ≠ 0 → StepClean f c k z :=
        supp_listOp_mul ((frame_bellL l.reverse).mono (img_mono fun x hx => by
          cases x <;> simp_all [isResIn]))
          (indep_stepClean hf c k l hnot) hZs
      intro z j hz
      rw [hYdef, Matrix.mul_assoc, Matrix.mul_assoc] at hz
      exact supp_mono_id_mul (supp_mono_id_mul hB) z j hz
    have S := step_records hf F sel c k Y hYs
    -- the next accumulated phase
    set θ' : Bits ι → ZMod 2 := fun z => θ z + destPh f F sel c k z with hθ'
    have hθ'i : Indep (img f isAnyRes) θ' := by
      intro z z' h
      simp only [hθ', hθ z z' h, indep_destPh hf F sel c k z z' h]
    have IH := ih hl' θ' hθ'i
    -- the step's output is the input of the remaining run
    have hmid : phOp (destPh f F sel c k) * Y =
        phOp (encSum f F l) * phOp θ' * Circ.listOp (bellL f l.reverse) * Z := by
      rw [hYdef, hθ', phOp_add]
      simp only [← Matrix.mul_assoc]
      rw [phOp_comm (destPh f F sel c k) (encSum f F l), Matrix.mul_assoc (phOp (encSum f F l)),
        phOp_comm (destPh f F sel c k) θ, ← Matrix.mul_assoc]
    have S' := S.congr_out (E₁ := phOp (encSum f F l) * phOp θ' *
      Circ.listOp (bellL f l.reverse) * Z) (V₁ := 1) (by rw [hmid])
    have R := (S'.seq IH).congr_out (E₁ := phOp (fun z => θ' z + destSum f F sel l z) * Z)
      (V₁ := 1) (by rw [Matrix.one_mul])
    -- the input
    have hin : phOp (encSum f F ((c, k) :: l)) * phOp θ *
        Circ.listOp (bellL f ((c, k) :: l).reverse) * Z =
        selQ (labX f) (rOut f c k) (encQ F c k) * Circ.listOp (encBell f c k) * Y := by
      have e1 : encSum f F ((c, k) :: l) = fun z => encPh f F (c, k) z + encSum f F l z := by
        funext z; simp [encSum]
      have e2 : bellL f ((c, k) :: l).reverse = bellL f l.reverse ++ encBell f c k := by
        simp [bellL]
      have e3 : phOp (encPh f F (c, k)) = selQ (labX f) (rOut f c k) (encQ F c k) := rfl
      have c1 : phOp (encSum f F l) * Circ.listOp (encBell f c k) =
          Circ.listOp (encBell f c k) * phOp (encSum f F l) := by
        unfold phOp
        refine mono_id_comm_listOp (frame_encBell c k) ?_
        intro z z' h
        simp only [indep_encSum hf F c k l hnot z z' h]
      have c2 : phOp θ * Circ.listOp (encBell f c k) = Circ.listOp (encBell f c k) * phOp θ := by
        unfold phOp
        refine mono_id_comm_listOp (frame_encBell c k) ?_
        intro z z' h
        have := (hθ.mono (img_mono fun x hx => by cases x <;> simp_all [isRes, isAnyRes]))
          z z' h
        simp only [this]
      rw [e1, phOp_add, e2, Circ.listOp_append, e3, hYdef]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (phOp θ), c2, Matrix.mul_assoc, ← Matrix.mul_assoc (phOp (encSum f F l)),
        c1, Matrix.mul_assoc]
    -- the output
    have hout : (fun z => θ z + destSum f F sel ((c, k) :: l) z) =
        fun z => θ' z + destSum f F sel l z := by
      funext z
      simp only [hθ', destSum, List.map_cons, List.sum_cons]
      ring
    rw [hin, hout]
    exact R

/-! ### The selected triple decoder -/

section Main

variable (f : PW Lz Lh Ls q H w → ι)

/-- **The selected triple decoder**: one step per encoded resource, in the order `resList`. -/
noncomputable def tripleDecoder (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    Circ ι :=
  runCirc f F sel (resList q H)

/-- Bell preparation of all destination pairs and all encoded pairs. -/
def allBell : List (Gate ι) := destBell f ++ bellL f (resList q H).reverse

/-- The encoded resources: the module `D_{F_{x,k,c}}` (selected by the outer label `x`) on the
output half `(a, b)` of every encoded pair `(c, k)`. -/
noncomputable def encMod (F : TData (Lz + Lh) q H w) : Op ι :=
  mono id fun z => sgn (∑ c, ∑ k : Enc q,
    Circ.zbil (encF F (z ∘ labX f) c k) (z ∘ portA (rOut f c k)) (z ∘ portB (rOut f c k)))

/-- The decoded resources: the module `D_{F_{x,sel(s),c}}` on the output half of each of the
three destination pairs of every triple `c`, coherently in the labels `x` and `s`. -/
noncomputable def destMod (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) : Op ι :=
  mono id fun z => sgn (∑ c, ∑ d : Fin 3,
    Circ.zbil (F (z ∘ labX f) (sel (z ∘ labS f)) c) (z ∘ portA (dOut f c d))
      (z ∘ portB (dOut f c d)))

end Main

/-- The record weights of the decoder: one teleportation of width `2 w_c` per encoded resource
`(c, k)`, so `∏_{(c,k)} 2^{4 w_c}` records, all with amplitude `2^{-2 (q² + 2q) Σ_c w_c}`
(`decWeights_eq`). They depend only on `q` and the widths, not on the labels or the input. -/
noncomputable def decWeights (q : ℕ) (w : Fin H → ℕ) : List ℝ :=
  wts ((resList q H).map fun p => w p.1 + w p.1)

lemma decWeights_weights (q : ℕ) (w : Fin H → ℕ) : Weights (decWeights q w) 1 :=
  wts_weights _

/-- Every record of the decoder has amplitude `2^{-2 (q² + 2q) Σ_c w_c}`. -/
lemma decWeights_eq (q : ℕ) (w : Fin H → ℕ) :
    ∀ g ∈ decWeights q w, g = (1 / 2 : ℝ) ^ (2 * (q * q + 2 * q) * ∑ c, w c) := by
  intro g hg
  rw [mem_wts _ g hg, sum_resList]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

section MainProof

variable {f : PW Lz Lh Ls q H w → ι}

omit [DecidableEq ι] in
lemma encMod_eq (F : TData (Lz + Lh) q H w) : encMod f F = phOp (encSum f F (resList q H)) := by
  unfold encMod phOp
  congr 1
  funext z
  congr 1
  rw [encSum, sum_resList]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro k _
  unfold encPh encQ
  rw [zquad_blockQ]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The destination phases of all steps assemble, by the three recoveries, into the selected
modules on the three destinations. -/
lemma destSum_resList (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) (z : Bits ι) :
    destSum f F sel (resList q H) z = ∑ c, ∑ d : Fin 3,
      Circ.zbil (F (z ∘ labX f) (sel (z ∘ labS f)) c) (z ∘ portA (dOut f c d))
        (z ∘ portB (dOut f c d)) := by
  rw [destSum, sum_resList]
  apply Finset.sum_congr rfl
  intro c _
  simp only [destPh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [encF, zbil_encVal]
  exact recover zmod2_add_self _ _ d

/-- **Eq. (170) (selected triple decoder), record form.** Let `E₀` be supported on clean inputs
(good one-hot indicators of both labels, all other gadget wires zero). Starting from the
encoded resources and identity destination pairs, every complete measurement record of the
decoder maps the input to the same nonnegative multiple of the decoded resources; the
multipliers `decWeights q w` depend only on `q` and the widths. -/
theorem tripleDecoder_records (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (E₀ : Matrix (Bits ι) K ℂ) (hE₀ : ∀ z j, E₀ z j ≠ 0 → Clean f z) :
    RecordsAre (tripleDecoder f F sel)
      (encMod f F * Circ.listOp (allBell f) * E₀)
      (destMod f F sel * Circ.listOp (destBell f) * E₀) 1 (decWeights q w) := by
  have hZ : ∀ z j, (Circ.listOp (destBell f) * E₀) z j ≠ 0 → CleanR f z :=
    supp_listOp_mul frame_destBell (indep_cleanR hf) (fun z j h => (hE₀ z j h).cleanR f)
  have R := run_records hf F sel (Circ.listOp (destBell f) * E₀) hZ (resList q H)
    (nodup_resList q H) (fun _ => 0) (fun _ _ _ => rfl)
  have hin : encMod f F * Circ.listOp (allBell f) * E₀ =
      phOp (encSum f F (resList q H)) * phOp (fun _ => 0) *
        Circ.listOp (bellL f (resList q H).reverse) * (Circ.listOp (destBell f) * E₀) := by
    rw [phOp_zero, Matrix.mul_one, allBell, Circ.listOp_append, encMod_eq]
    simp only [Matrix.mul_assoc]
  have hout : phOp (fun z => (fun _ => (0 : ZMod 2)) z + destSum f F sel (resList q H) z) *
      (Circ.listOp (destBell f) * E₀) = destMod f F sel * Circ.listOp (destBell f) * E₀ := by
    rw [← Matrix.mul_assoc]
    congr 2
    unfold phOp destMod
    congr 1
    funext z
    dsimp only
    rw [zero_add, destSum_resList]
  rw [hin]
  exact R.congr_out (by rw [hout])

/-- **Eq. (170), weighted form**: the decoder transfers the encoded resources to the decoded
resources with total weight one (`TransfersW … 1`). -/
theorem tripleDecoder_transfers (hf : Function.Injective f) (F : TData (Lz + Lh) q H w)
    (sel : Bits (Fin Ls) → Fin q × Fin q) {K : Type*} [Fintype K] [DecidableEq K]
    (E₀ : Matrix (Bits ι) K ℂ) (hE₀ : ∀ z j, E₀ z j ≠ 0 → Clean f z) :
    Transfers (tripleDecoder f F sel)
      (encMod f F * Circ.listOp (allBell f) * E₀)
      (destMod f F sel * Circ.listOp (destBell f) * E₀) 1 :=
  (tripleDecoder_records hf F sel E₀ hE₀).transfersW (decWeights_weights q w)

/-! ### Cost -/

lemma tcount_stepCirc (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q)
    (c : Fin H) (k : Enc q) :
    (stepCirc f F sel c k).tcount ≤ 12 * w c + (w c + w c + 1) * (2 * 2 ^ Lz) := by
  unfold stepCirc
  rw [Circ.tcount_seq, Circ.tcount_seq, Circ.tcount_ofList, Circ.tcount_ofList, cost_routeGates,
    List.map_reverse, List.sum_reverse, cost_routeGates]
  have := tcount_teleport_le (feedR f c) (rRef f c k) (rOut f c k)
    (Circ.selCorrS (indZ f) (indX f) (scW f) (ldW f) (rOut f c k) (encQ F c k))
    ((w c + w c + 1) * (2 * 2 ^ Lz)) (fun u v => (Circ.cost_selCorrS _ _ _ _ _ _ u v).le)
  omega

omit [Fintype ι] in
lemma tcount_seqAll (cs : List (Circ ι)) : (seqAll cs).tcount = (cs.map Circ.tcount).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [seqAll, Circ.tcount_seq, ih]

/-- **Cost of the selected triple decoder**: the Toffolis of the controlled routing,
`12 (q² + 2q) Σ_c w_c`, and the split loads of the corrections, `2^{Lz+1}` Toffolis per
correction bit. Flag loads, Bell measurements and resets are Clifford. -/
theorem tcount_tripleDecoder (F : TData (Lz + Lh) q H w) (sel : Bits (Fin Ls) → Fin q × Fin q) :
    (tripleDecoder f F sel).tcount ≤
      (q * q + 2 * q) * ∑ c, (12 * w c + (w c + w c + 1) * (2 * 2 ^ Lz)) := by
  unfold tripleDecoder runCirc
  rw [tcount_seqAll, List.map_map]
  calc ((resList q H).map (Circ.tcount ∘ fun p : Fin H × Enc q => stepCirc f F sel p.1 p.2)).sum
      ≤ ((resList q H).map fun p : Fin H × Enc q =>
          12 * w p.1 + (w p.1 + w p.1 + 1) * (2 * 2 ^ Lz)).sum := by
        apply List.sum_le_sum
        intro p _
        exact tcount_stepCirc F sel p.1 p.2
    _ = (q * q + 2 * q) * ∑ c, (12 * w c + (w c + w c + 1) * (2 * 2 ^ Lz)) := by
        rw [sum_resList]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring

end MainProof

end Parity

end Graded
