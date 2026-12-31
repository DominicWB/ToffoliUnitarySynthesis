import GradedSynthesis.Supply.PackedLayout
import GradedSynthesis.BankD.Router
import GradedSynthesis.Level.USupplyCounts

/-!
# Proposition 6.3 with explicit instruction costs

Under the hypotheses of `Graded.Supply.JointPrep.prop53_joint_preparation`, take `M` groups of `q^2` programs, `L` triples of width `w` per program, and a graph
with `R` vertices on each side carrying `M` edge-disjoint induced matchings `m` of size
`h = (q^2 + 2 q) L` (`Bank.IsBank m`), and a router `rt : Bank.Router R h` passing `BatchW.Tests`
with `rt.k * 2 ^ rt.k ≤ c_rt * R` and `2 ^ rt.k ≤ c_rt * R`, this file constructs a standalone
elementary circuit implementing Eq. (176):

  `|ξ⟩ |φ_{F̂}⟩ |0⟩^{⊗ 6 w L} ↦ |ξ⟩ |0⟩^{⊗ 2 R w} ⊗_{τ=1}^L |φ_{F_{ξ,τ}}⟩^{⊗ 3}`

with record amplitude `2^{-R w}` for each of the `2^{2 R w}` measurement outcomes (`teleWeights (R * w)`),
using `O(R w)` elementary operations and `O(R w)` auxiliary qubits apart from reading and erasing
`O(R w)` instruction bits (parity indicators, routing switches/enables, and teleportation
correction words).

* `JPW`: wire layout separating the preserved label `lab`, parent register `par`, `3 L` output
  registers `dst`, `O(R w)` instruction-bit registers, and `O(R w)` auxiliary qubits.
* `jpCirc` accepts lists of gates. The theorem requires valid parity, routing and correction loaders,
  length and Toffoli caps for corrections, positive parameters and the stated input support.
* `prop53_joint_preparation` gives the legalised circuit exact record semantics (`RecordsAre` with `teleWeights (R * w)`),
  parent reset, auxiliary restoration, elementary circuit (`Elem`), and explicit `O(R w)` bounds
  on core operations, core Toffoli gates, auxiliary qubits, and instruction bits.
* `prop53_joint_preparation_binRouter`: concrete universal-constant specialisation using
  `BankD.binRouter` (`c_rt = 1`).
* `prop53_joint_preparation_fixed`: concrete specialisation for a single fixed matrix `F̂`
  (`Lx = 0`, Eq. (176)) with an explicit `≤ 2 R w + 1`-gate `X`-loader for corrections.
* `prop53_joint_preparation_abstract`: the proposition for any coherent copying and erasing of the
  registers (`CopyEraseSpec`). The two circuits contain no `T` or `T†` gates, and the
  copying circuit uses only the wires `CopyWire`. Beyond this the contract asks only for their
  action on clean basis states. Their gates need not be classical, and they may contain
  measurements.
  `CopyEraseSpec.ofActs` and `CopyEraseSpec.ofClassical` construct contracts, and
  `CopyEraseSpec.sum_sq_weights` shows that the record probabilities sum to one.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace Graded

namespace Supply

namespace JointPrep

open Parity Bank Circ

/-! ### Wire layout -/

/-- Auxiliary and instruction wires outside the supply registers and parent register:
left/right banks, routing intermediates, left/right routing control bits, and correction word. -/
abbrev AuxW (w R k : ℕ) : Type :=
  (Fin R × Fin w) ⊕ (Fin R × Fin w) ⊕ (Fin k → Bool) ⊕
    (SwI k ⊕ (Fin R × Fin 3)) ⊕ (SwI k ⊕ (Fin R × Fin 3)) ⊕
    (Fin (R * w + R * w) ⊕ Unit)

/-- Complete wire type for Proposition 6.3:
* `Supply.Reg Lξ q L w` (preserved label `lab`, parity indicators `pI`, parity flags,
  `3 L` destination phase-state registers `yW`, and `h = (q^2 + 2 q) L` stored registers `sW`);
* `Fin (R * w + R * w)` (parent phase-state register `par`);
* `AuxW w R k` (banks, routing intermediates, routing controls, and correction word). -/
abbrev JPW (Lξ q L w R k : ℕ) : Type :=
  Reg Lξ q L w ⊕ Fin (R * w + R * w) ⊕ AuxW w R k

section Layout

variable (Lξ q L w R k : ℕ)

/-- Supply registers placed on `JPW`. -/
def jpW : Wires (JPW Lξ q L w R k) Lξ q L w := ⟨Sum.inl, Sum.inl_injective⟩

/-- Preserved label register `ξ`. -/
def labW (i : Fin Lξ) : JPW Lξ q L w R k := (jpW Lξ q L w R k).lab i

/-- Parent phase-state register (`2 R w` qubits). -/
def parW (i : Fin (R * w + R * w)) : JPW Lξ q L w R k := .inr (.inl i)

/-- Destination output registers (`6 L w` qubits for the `3 L` phase states). -/
def dstW (c : Fin L) (d : Fin 3) (β : Fin (w + w)) : JPW Lξ q L w R k :=
  (jpW Lξ q L w R k).yW c d β

/-- Left bank register (`R w` qubits). -/
def bLW (r : Fin R) (b : Fin w) : JPW Lξ q L w R k := .inr (.inr (.inl (r, b)))

/-- Right bank register (`R w` qubits). -/
def bRW (r : Fin R) (b : Fin w) : JPW Lξ q L w R k := .inr (.inr (.inr (.inl (r, b))))

/-- Flattened bank register (`2 R w` qubits: left bank followed by right bank). -/
def bankRegW : Fin (R * w + R * w) → JPW Lξ q L w R k :=
  Fin.append (fun p => bLW Lξ q L w R k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun p => bRW Lξ q L w R k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)

/-- Routing intermediate wires (`2^k` qubits). -/
def midW (p : Fin k → Bool) : JPW Lξ q L w R k := .inr (.inr (.inr (.inr (.inl p))))

/-- Left routing switch instruction bits (`k 2^k` bits). -/
def swLW (s : SwI k) : JPW Lξ q L w R k := .inr (.inr (.inr (.inr (.inr (.inl (.inl s))))))

/-- Left routing link-enable instruction bits (`3 R` bits). -/
def enLW (r : Fin R) (l : Fin 3) : JPW Lξ q L w R k :=
  .inr (.inr (.inr (.inr (.inr (.inl (.inr (r, l)))))))

/-- Right routing switch instruction bits (`k 2^k` bits). -/
def swRW (s : SwI k) : JPW Lξ q L w R k :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl s)))))))

/-- Right routing link-enable instruction bits (`3 R` bits). -/
def enRW (r : Fin R) (l : Fin 3) : JPW Lξ q L w R k :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (r, l))))))))

/-- Correction mask instruction bits (`2 R w` bits). -/
def cMaskW (i : Fin (R * w + R * w)) : JPW Lξ q L w R k :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))

/-- Correction scalar instruction bit (`1` bit). -/
def cBitW : JPW Lξ q L w R k := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))

/-- Left routing gadget wire placement directly from the first halves of `sW`. -/
def fLW : RtW R (nEv q L) w k → JPW Lξ q L w R k
  | .bank r b => bLW Lξ q L w R k r b
  | .src e b => (jpW Lξ q L w R k).sW (evE q L e).1 (evE q L e).2 (Fin.castAdd w b)
  | .mid p => midW Lξ q L w R k p
  | .sw s => swLW Lξ q L w R k s
  | .en r l => enLW Lξ q L w R k r l

/-- Right routing gadget wire placement directly from the second halves of `sW`. -/
def fRW : RtW R (nEv q L) w k → JPW Lξ q L w R k
  | .bank r b => bRW Lξ q L w R k r b
  | .src e b => (jpW Lξ q L w R k).sW (evE q L e).1 (evE q L e).2 (Fin.natAdd w b)
  | .mid p => midW Lξ q L w R k p
  | .sw s => swRW Lξ q L w R k s
  | .en r l => enRW Lξ q L w R k r l

/-- Number of auxiliary qubits in `JPW` (all wires other than `lab`, `par`, and `dst`, including
all instruction-bit registers). -/
def auxQubits : ℕ :=
  (q * q + 2 * q + 2 * (q * q) + L * ((q * q + 2 * q) * (w + w))) +
    (2 * (R * w) + 2 ^ k + 2 * (k * 2 ^ k + 3 * R) + (R * w + R * w + 1))

/-- Number of instruction bits read and erased: parity indicators (`q^2`), routing controls
(`2 (k 2^k + 3 R)`), and teleportation correction word (`2 R w + 1`). -/
def instrBits : ℕ :=
  q * q + 2 * (k * 2 ^ k + 3 * R) + (R * w + R * w + 1)

theorem card_JPW :
    Fintype.card (JPW Lξ q L w R k) =
      Lξ + (R * w + R * w) + L * (3 * (w + w)) + auxQubits q L w R k := by
  have hreg := Wires.card_reg (L := Lξ) (q := q) (H := L) (w := w)
  simp only [JPW, AuxW, auxQubits, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_unit, card_SwI, hreg]
  ring

end Layout

/-! ### Wire injectivity and disjointness -/

section Wiring

variable {Lξ q L w R k : ℕ}

lemma fLW_injective : Function.Injective (fLW Lξ q L w R k) := by
  intro x y hxy
  cases x <;> cases y <;> simp [fLW, bLW, midW, swLW, enLW, jpW, Wires.sW] at hxy
  · exact congrArg₂ _ hxy.1 hxy.2
  · obtain rfl := evE_inj hxy.1 hxy.2.1
    exact congrArg _ hxy.2.2
  · exact congrArg _ hxy
  · exact congrArg _ hxy
  · exact congrArg₂ _ hxy.1 hxy.2

lemma fRW_injective : Function.Injective (fRW Lξ q L w R k) := by
  intro x y hxy
  cases x <;> cases y <;> simp [fRW, bRW, midW, swRW, enRW, jpW, Wires.sW] at hxy
  · exact congrArg₂ _ hxy.1 hxy.2
  · obtain rfl := evE_inj hxy.1 hxy.2.1
    exact congrArg _ hxy.2.2
  · exact congrArg _ hxy
  · exact congrArg _ hxy
  · exact congrArg₂ _ hxy.1 hxy.2

lemma parW_injective : Function.Injective (parW Lξ q L w R k) := fun _ _ h => by
  simpa [parW] using h

lemma feedWires_jp :
    FeedWires (parW Lξ q L w R k) (bankRegW Lξ q L w R k) (labW Lξ q L w R k) where
  hr := parW_injective
  hro i j := by
    by_cases hj : (j : ℕ) < R * w
    · simp [bankRegW, Fin.append, Fin.addCases, hj, parW, bLW]
    · simp [bankRegW, Fin.append, Fin.addCases, hj, parW, bRW]
  hlr i j := by simp [labW, jpW, Wires.lab, parW]

lemma bankRegW_castAdd (p : Fin (R * w)) :
    bankRegW Lξ q L w R k (Fin.castAdd (R * w) p) =
      bLW Lξ q L w R k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  simp [bankRegW, Fin.append_left]

lemma bankRegW_natAdd (p : Fin (R * w)) :
    bankRegW Lξ q L w R k (Fin.natAdd (R * w) p) =
      bRW Lξ q L w R k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  unfold bankRegW
  rw [Fin.append_right]

end Wiring

/-! ### Elementary gate-list properties of `Bank.Router.route` -/

section RouteElem

variable {R h w : ℕ} (rt : Router R h)

lemma route_elem : ∀ g ∈ (rt.route (q := w)), g.Elem := by
  intro g hg
  simp only [Router.route, List.mem_flatMap, Router.planeG, List.mem_append,
    List.mem_reverse] at hg
  obtain ⟨b, -, hg⟩ := hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · simp only [Router.cpG, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    simp [Gate.Elem]
  · simp only [Router.netG, List.mem_flatMap] at hg
    obtain ⟨s, hs, hg⟩ := hg
    have hne : s.2.1 ≠ s.2.2 := net_ne rt.k s hs
    simp only [fred, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp [Gate.Elem, hne.symm]
    · simp [Gate.Elem, hne]
    · simp [Gate.Elem, hne.symm]
  · simp only [Router.lkT, List.map_map, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨_, ⟨_, -, _, -, rfl⟩, rfl⟩ := hg
    simp [tofOf, Gate.Elem]
  · simp only [Router.netG, List.mem_flatMap] at hg
    obtain ⟨s, hs, hg⟩ := hg
    have hne : s.2.1 ≠ s.2.2 := net_ne rt.k s hs
    simp only [fred, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp [Gate.Elem, hne.symm]
    · simp [Gate.Elem, hne]
    · simp [Gate.Elem, hne.symm]
  · simp only [Router.cpG, List.mem_map] at hg
    obtain ⟨_, -, rfl⟩ := hg
    simp [Gate.Elem]

lemma tof_route : ((rt.route (q := w)).map Gate.tof).sum ≤ w * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  rw [← rt.cost_route]
  exact List.sum_le_sum fun g _ => g.tof_le_cost

lemma length_netG : (rt.netG (q := w)).length = 3 * (rt.k * 2 ^ rt.k) := by
  unfold Router.netG
  rw [List.length_flatMap]
  have h1 : ∀ s ∈ net rt.k, (fred (RtW.sw s.1) (RtW.mid s.2.1) (RtW.mid s.2.2) :
      List (Gate (RtW R h w rt.k))).length = 3 := fun _ _ => rfl
  rw [List.map_congr_left h1, List.map_const', List.sum_replicate, length_net, smul_eq_mul]
  ring

lemma length_route :
    (rt.route (q := w)).length = w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  have hp : ∀ b : Fin w, (rt.planeG b).length = 2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R := by
    intro b
    have hcp : (rt.cpG b).length = h := by simp [Router.cpG]
    have hlk : ((rt.lkT b).map tofOf).length = 3 * R := by
      simp only [List.length_map, Router.lkT, List.length_flatMap, List.length_cons,
        List.length_nil, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      ring
    simp only [Router.planeG, List.length_append, List.length_reverse, hcp, hlk, length_netG]
    ring
  rw [Router.route, List.length_flatMap]
  simp only [hp, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

lemma gate_elem_map {α β : Type*} {f : α → β} (hf : Function.Injective f) {g : Gate α}
    (hg : g.Elem) : (g.map f).Elem := by
  cases g <;> simp only [Gate.map, Gate.Elem] at hg ⊢
  all_goals first
    | trivial
    | exact fun h => hg (hf h)
    | exact ⟨fun h => hg.1 (hf h), fun h => hg.2.1 (hf h), fun h => hg.2.2 (hf h)⟩

lemma classical_map {α β : Type*} (f : α → β) {g : Gate α} (hg : Classical g) :
    Classical (g.map f) := by
  cases g <;> simp only [Gate.map, Classical] at hg ⊢ <;> exact hg

lemma listFn_eq_of_actsAs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gs : List (Gate ι)} {P : Bits ι → Prop} {fn : Bits ι → Bits ι}
    (hcl : ∀ g ∈ gs, Classical g) (hact : ActsAs gs P fn) (z : Bits ι) (hz : P z) :
    listFn gs z = fn z := by
  have h1 := hact z hz (listFn gs z)
  rw [listOp_classical gs hcl, mono_apply, if_pos rfl] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

end RouteElem

/-! ### Core routing + teleportation phase -/

section Core

variable {Lξ Lx M q L w R : ℕ}
variable (hw : 0 < w)
variable (outerOf : Bits (Fin Lξ) → Bits (Fin Lx))
variable (grpOf : Bits (Fin Lξ) → Fin M)
variable (posOf : Bits (Fin Lξ) → Fin q × Fin q)
variable (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
variable (m : Fin M → Fin (nEv q L) → Fin R × Fin R)
variable (rt : Router R (nEv q L))

/-- The binary matrix of triple `τ` selected by label `ξ`. -/
def selMat (ξ : Bits (Fin Lξ)) (τ : Fin L) : Matrix (Fin w) (Fin w) (ZMod 2) :=
  G (outerOf ξ) (grpOf ξ) (posOf ξ) τ

/-- Supply data indexed by the preserved label `ξ` and entry `p`. -/
def jpData : Data Lξ q L w :=
  fun ξ p τ => G (outerOf ξ) (grpOf ξ) p τ

/-- Dense packed binary matrix `F̂_x` of width `R w` for outer label `x`. -/
noncomputable def jpFhat (x : Bits (Fin Lx)) : Matrix (Fin (R * w)) (Fin (R * w)) (ZMod 2) :=
  BatchW.Fhat (oneTile (nEv q L) w hw) m (bankData (evE q L) G x)

/-- Quadratic form of `F̂_{outerOf ξ}` on the `2 R w` parent wires. -/
noncomputable def jpQ (ξ : Bits (Fin Lξ)) :
    Matrix (Fin (R * w + R * w)) (Fin (R * w + R * w)) (ZMod 2) :=
  blockQ (jpFhat hw G m (outerOf ξ))

/-- Both-side routing gate list on `JPW`: left scatter then right scatter (no `M`-dependent
setting loads). -/
noncomputable def routeBoth : List (Gate (JPW Lξ q L w R rt.k)) :=
  (rt.route (q := w)).map (Gate.map (fLW Lξ q L w R rt.k)) ++
    (rt.route (q := w)).map (Gate.map (fRW Lξ q L w R rt.k))

/-- Core phase-teleportation consumption with a word-register correction loader `ldCorr`. -/
noncomputable def coreFeed
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))) :
    Circ (JPW Lξ q L w R rt.k) :=
  (Circ.ofList (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt)).seq
    ((Circ.feedWith (parW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k)
      (Circ.wordCorr ldCorr (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
        (bankRegW Lξ q L w R rt.k))).seq
      (Circ.ofList (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).reverse))

/-- Full Proposition 6.3 circuit:
1. Load parity indicators (`ldPar`) and routing instructions (`ldRt`);
2. Prepare uniform superpositions on the `3 L` destination registers (`hY`), run parity flags and
   copies (`fwd`), route left/right banks (`routeBoth`), consume the parent phase state (`feedWith`
   with `wordCorr ldCorr`), unroute (`routeBoth.reverse`), undo copies and flags (`fwd.reverse`);
3. Erase routing instructions (`ldRt.reverse`) and parity indicators (`ldPar.reverse`). -/
noncomputable def jpCirc
    (ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k)))
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))) :
    Circ (JPW Lξ q L w R rt.k) :=
  (Circ.ofList (ldPar ++ ldRt)).seq
    (((Circ.ofList (jpW Lξ q L w R rt.k).hY).seq
      ((jpW Lξ q L w R rt.k).circ (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr))).seq
      (Circ.ofList (ldPar ++ ldRt).reverse))

/-- Clean auxiliary state on `JPW`: all auxiliary and instruction registers are `0` (only `lab`,
`par`, and `dst` may be nonzero; `par` and `dst` are specified separately in Eq. (176)). -/
def CleanAux (z : Bits (JPW Lξ q L w R rt.k)) : Prop :=
  (jpW Lξ q L w R rt.k).Clean z ∧
  (∀ p, z ((jpW Lξ q L w R rt.k).pI p) = false) ∧
  (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
  (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
  (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
  (∀ s, z (swLW Lξ q L w R rt.k s) = false) ∧
  (∀ r l, z (enLW Lξ q L w R rt.k r l) = false) ∧
  (∀ s, z (swRW Lξ q L w R rt.k s) = false) ∧
  (∀ r l, z (enRW Lξ q L w R rt.k r l) = false) ∧
  (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧
  z (cBitW Lξ q L w R rt.k) = false

/-- Post-instruction-load state: clean auxiliary scratch, one-hot parity indicators at `posOf ξ`,
and routing controls loaded for `m (grpOf ξ)`. -/
def Loaded (z : Bits (JPW Lξ q L w R rt.k)) : Prop :=
  (jpW Lξ q L w R rt.k).Clean z ∧
  (∀ p, z ((jpW Lξ q L w R rt.k).pI p) = decide (p = posOf (z ∘ labW Lξ q L w R rt.k))) ∧
  (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
  (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
  (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
  (∀ s, z (swLW Lξ q L w R rt.k s) =
    rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
  (∀ r l, z (enLW Lξ q L w R rt.k r l) =
    rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
  (∀ s, z (swRW Lξ q L w R rt.k s) =
    rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
  (∀ r l, z (enRW Lξ q L w R rt.k r l) =
    rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
  (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧
  z (cBitW Lξ q L w R rt.k) = false

/-- Specification of the parity-indicator instruction loader `ldPar`: classical, elementary,
touches only `lab` and `pI` (with targets only in `pI`), and writes the one-hot indicator of
`posOf ξ`. -/
structure ValidParLoader (ldPar : List (Gate (JPW Lξ q L w R rt.k))) : Prop where
  classical : ∀ g ∈ ldPar, Classical g
  elem : ∀ g ∈ ldPar, g.Elem
  frame : Frame ldPar (fun v => (∃ i, labW Lξ q L w R rt.k i = v) ∨
    ∃ p, (jpW Lξ q L w R rt.k).pI p = v)
  targets : ∀ g ∈ ldPar, ∀ v ∈ g.targets, ∃ p, (jpW Lξ q L w R rt.k).pI p = v
  loads : ∀ z, (∀ p, z ((jpW Lξ q L w R rt.k).pI p) = false) →
    ∀ p, listFn ldPar z ((jpW Lξ q L w R rt.k).pI p) =
      decide (p = posOf (z ∘ labW Lξ q L w R rt.k))

/-- Specification of the routing-instruction loader `ldRt`: classical, elementary, touches only
`lab` and `(swL, enL, swR, enR)` (with targets only in `(swL, enL, swR, enR)`), and writes the
routing settings for `m (grpOf ξ)`. -/
structure ValidRtLoader (ldRt : List (Gate (JPW Lξ q L w R rt.k))) : Prop where
  classical : ∀ g ∈ ldRt, Classical g
  elem : ∀ g ∈ ldRt, g.Elem
  frame : Frame ldRt (fun v => (∃ i, labW Lξ q L w R rt.k i = v) ∨
    (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
    (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v))
  targets : ∀ g ∈ ldRt, ∀ v ∈ g.targets,
    (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
    (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v)
  loads : ∀ z,
    (∀ s, z (swLW Lξ q L w R rt.k s) = false) →
    (∀ r l, z (enLW Lξ q L w R rt.k r l) = false) →
    (∀ s, z (swRW Lξ q L w R rt.k s) = false) →
    (∀ r l, z (enRW Lξ q L w R rt.k r l) = false) →
    (∀ s, listFn ldRt z (swLW Lξ q L w R rt.k s) =
      rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
    (∀ r l, listFn ldRt z (enLW Lξ q L w R rt.k r l) =
      rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
    (∀ s, listFn ldRt z (swRW Lξ q L w R rt.k s) =
      rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
    (∀ r l, listFn ldRt z (enRW Lξ q L w R rt.k r l) =
      rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l)

/-- Specification of the correction-word instruction loader `ldCorr`: for each measurement outcome
`s`, classical, acts only on `(cMask, cBit)`, and writes the correction mask and scalar bit of
`F̂_{outerOf ξ}`. -/
structure ValidCorrLoader
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))) : Prop where
  classical : ∀ s, ∀ g ∈ ldCorr s, Classical g
  elem : ∀ s, ∀ g ∈ ldCorr s, g.Elem
  targets : ∀ s, ∀ g ∈ ldCorr s, ∀ v ∈ g.targets,
    (∃ i, cMaskW Lξ q L w R rt.k i = v) ∨ cBitW Lξ q L w R rt.k = v
  loads : ∀ s z,
    (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) → z (cBitW Lξ q L w R rt.k) = false →
    listFn (ldCorr s) z ∘ cMaskW Lξ q L w R rt.k =
      corrMask (jpQ hw outerOf G m) s (z ∘ labW Lξ q L w R rt.k) ∧
    listFn (ldCorr s) z (cBitW Lξ q L w R rt.k) =
      corrBit (jpQ hw outerOf G m) s (z ∘ labW Lξ q L w R rt.k)

/-! ### Routing semantics on `JPW` -/

lemma routeBoth_classical : ∀ g ∈ routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt, Classical g := by
  intro g hg
  simp only [routeBoth, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · exact classical_map _ (rt.route_classical g' hg')
  · exact classical_map _ (rt.route_classical g' hg')

lemma routeBoth_elem : ∀ g ∈ routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt, g.Elem := by
  intro g hg
  simp only [routeBoth, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · exact gate_elem_map fLW_injective (route_elem rt g' hg')
  · exact gate_elem_map fRW_injective (route_elem rt g' hg')

/-- Only `bL`, `bR`, and `mid` are targets of `routeBoth`. -/
lemma routeBoth_frame :
    Frame (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt)
      (fun v => (∃ r b, bLW Lξ q L w R rt.k r b = v) ∨ (∃ r b, bRW Lξ q L w R rt.k r b = v) ∨
        (∃ p, midW Lξ q L w R rt.k p = v) ∨ (∃ e b, (jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 b = v) ∨
        (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
        (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v)) := by
  intro g hg v hv
  simp only [routeBoth, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', -, rfl⟩ | ⟨g', -, rfl⟩
  · rw [Gate.wires_map, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    cases u with
    | bank r b => exact Or.inl ⟨r, b, rfl⟩
    | src e b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, Fin.castAdd w b, rfl⟩)))
    | mid p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    | sw s => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))))
    | en r l => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, l, rfl⟩)))))
  · rw [Gate.wires_map, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    cases u with
    | bank r b => exact Or.inr (Or.inl ⟨r, b, rfl⟩)
    | src e b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, Fin.natAdd w b, rfl⟩)))
    | mid p => exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
    | sw s => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))))))
    | en r l => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, l, rfl⟩))))))

/-- Effect of `routeBoth` on any basis state with clean `bL`, `bR`, `mid` and loaded routing
settings for `m a`: left/right banks receive the routed stored registers, and all other wires are
unchanged. -/
lemma listFn_routeBoth (hm : IsBank m) (hrt : BatchW.Tests m rt) (a : Fin M)
    (z : Bits (JPW Lξ q L w R rt.k))
    (hbL : ∀ r b, z (bLW Lξ q L w R rt.k r b) = false)
    (hbR : ∀ r b, z (bRW Lξ q L w R rt.k r b) = false)
    (hmid : ∀ p, z (midW Lξ q L w R rt.k p) = false)
    (hswL : ∀ s, z (swLW Lξ q L w R rt.k s) = rt.swSet (BatchW.lstL m a) s)
    (henL : ∀ r l, z (enLW Lξ q L w R rt.k r l) = rt.enSet (BatchW.lstL m a) r l)
    (hswR : ∀ s, z (swRW Lξ q L w R rt.k s) = rt.swSet (BatchW.lstR m a) s)
    (henR : ∀ r l, z (enRW Lξ q L w R rt.k r l) = rt.enSet (BatchW.lstR m a) r l) :
    let z' := listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z
    (∀ r b, bv (z' (bLW Lξ q L w R rt.k r b)) =
      ∑ e : Fin (nEv q L), if (m a e).1 = r then
        bv (z ((jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 (Fin.castAdd w b))) else 0) ∧
    (∀ r b, bv (z' (bRW Lξ q L w R rt.k r b)) =
      ∑ e : Fin (nEv q L), if (m a e).2 = r then
        bv (z ((jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 (Fin.natAdd w b))) else 0) ∧
    (∀ v, (∀ r b, bLW Lξ q L w R rt.k r b ≠ v) → (∀ r b, bRW Lξ q L w R rt.k r b ≠ v) →
      z' v = z v) := by
  have hclL : ∀ g ∈ (rt.route (q := w)).map (Gate.map (fLW Lξ q L w R rt.k)), Classical g := by
    intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact classical_map _ (rt.route_classical g' hg')
  have hclR : ∀ g ∈ (rt.route (q := w)).map (Gate.map (fRW Lξ q L w R rt.k)), Classical g := by
    intro g hg; obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact classical_map _ (rt.route_classical g' hg')
  have h1 : listFn ((rt.route (q := w)).map (Gate.map (fLW Lξ q L w R rt.k))) z =
      Function.extend (fLW Lξ q L w R rt.k) (rt.routeFn (z ∘ fLW Lξ q L w R rt.k)) z := by
    have hact := ActsAs.map (f := fLW Lξ q L w R rt.k) fLW_injective (rt.actsAs_route (q := w))
    have hc : rt.Clean (z ∘ fLW Lξ q L w R rt.k) := fun p => hmid p
    exact listFn_eq_of_actsAs hclL hact z hc
  set z₁ := listFn ((rt.route (q := w)).map (Gate.map (fLW Lξ q L w R rt.k))) z with hz₁def
  have hz₁_off : ∀ v, (∀ r b, bLW Lξ q L w R rt.k r b ≠ v) → z₁ v = z v := by
    intro v hv
    rw [h1]
    by_cases hmem : ∃ u, fLW Lξ q L w R rt.k u = v
    · obtain ⟨u, rfl⟩ := hmem
      rw [fLW_injective.extend_apply]
      cases u with
      | bank r b => exact absurd rfl (hv r b)
      | src e b => rfl
      | mid p => rfl
      | sw s => rfl
      | en r l => rfl
    · exact Function.extend_apply' _ _ _ hmem
  have h2 : listFn ((rt.route (q := w)).map (Gate.map (fRW Lξ q L w R rt.k))) z₁ =
      Function.extend (fRW Lξ q L w R rt.k) (rt.routeFn (z₁ ∘ fRW Lξ q L w R rt.k)) z₁ := by
    have hact := ActsAs.map (f := fRW Lξ q L w R rt.k) fRW_injective (rt.actsAs_route (q := w))
    have hc : rt.Clean (z₁ ∘ fRW Lξ q L w R rt.k) := fun p => by
      show z₁ (midW Lξ q L w R rt.k p) = false
      rw [hz₁_off _ (fun _ _ => by simp [bLW, midW]), hmid p]
    exact listFn_eq_of_actsAs hclR hact z₁ hc
  have hz₂_off : ∀ v, (∀ r b, bRW Lξ q L w R rt.k r b ≠ v) →
      listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z v = z₁ v := by
    intro v hv
    simp only [routeBoth, listFn_append, Function.comp_apply, ← hz₁def, h2]
    by_cases hmem : ∃ u, fRW Lξ q L w R rt.k u = v
    · obtain ⟨u, rfl⟩ := hmem
      rw [fRW_injective.extend_apply]
      cases u with
      | bank r b => exact absurd rfl (hv r b)
      | src e b => rfl
      | mid p => rfl
      | sw s => rfl
      | en r l => rfl
    · exact Function.extend_apply' _ _ _ hmem
  refine ⟨fun r b => ?_, fun r b => ?_, fun v hvL hvR => ?_⟩
  · rw [hz₂_off _ (fun _ _ => by simp [bRW, bLW]), h1]
    show bv (Function.extend (fLW Lξ q L w R rt.k) (rt.routeFn (z ∘ fLW Lξ q L w R rt.k)) z
      (fLW Lξ q L w R rt.k (RtW.bank r b))) = _
    rw [fLW_injective.extend_apply,
      rt.routeFn_bank_of_set (z ∘ fLW Lξ q L w R rt.k) (BatchW.lstL m a) (hm.left_inj a)
        (hrt a).1 hswL henL r b]
    show bv (z (bLW Lξ q L w R rt.k r b)) + _ = _
    rw [hbL r b, bv_false, zero_add]
    rfl
  · simp only [routeBoth, listFn_append, Function.comp_apply, ← hz₁def, h2]
    show bv (Function.extend (fRW Lξ q L w R rt.k) (rt.routeFn (z₁ ∘ fRW Lξ q L w R rt.k)) z₁
      (fRW Lξ q L w R rt.k (RtW.bank r b))) = _
    rw [fRW_injective.extend_apply,
      rt.routeFn_bank_of_set (z₁ ∘ fRW Lξ q L w R rt.k) (BatchW.lstR m a) (hm.right_inj a)
        (hrt a).2
        (fun s => by
          show z₁ (swRW Lξ q L w R rt.k s) = _
          rw [hz₁_off _ (fun _ _ => by simp [bLW, swRW]), hswR s])
        (fun r' l' => by
          show z₁ (enRW Lξ q L w R rt.k r' l') = _
          rw [hz₁_off _ (fun _ _ => by simp [bLW, enRW]), henR r' l']) r b]
    have hbR1 : z₁ (bRW Lξ q L w R rt.k r b) = false := by
      rw [hz₁_off _ (fun _ _ => by simp [bLW, bRW]), hbR r b]
    show bv (z₁ (bRW Lξ q L w R rt.k r b)) + _ = _
    rw [hbR1, bv_false, zero_add]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [BatchW.lstR]
    split_ifs
    · show bv (z₁ ((jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 (Fin.natAdd w b))) = _
      rw [hz₁_off _ (fun _ _ => by simp [bLW, jpW, Wires.sW])]
    · rfl
  · rw [hz₂_off v hvR, hz₁_off v hvL]

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.routeBoth_conj_selQ`. Conjugating the bank phase `selQ labW bankRegW (jpQ ...)` by `routeBoth` gives the joint phase
`(jpW).jointPh (jpData ...)` on loaded inputs. -/
lemma routeBoth_conj_selQ (hm : IsBank m) (hrt : BatchW.Tests m rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (Y : Matrix (Bits (JPW Lξ q L w R rt.k)) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 →
      (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
      (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
      (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
      (∀ s, z (swLW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enLW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ s, z (swRW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enRW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l)) :
    listOp (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).reverse *
      (selQ (labW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        (listOp (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) * Y)) =
      phOp ((jpW Lξ q L w R rt.k).jointPh (jpData outerOf grpOf G)) * Y := by
  have hcl := routeBoth_classical (Lξ := Lξ) (q := q) (L := L) (w := w) rt
  have hcl_rev : ∀ g ∈ (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).reverse, Classical g :=
    fun g hg => hcl g (List.mem_reverse.1 hg)
  have hconj : listOp (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).reverse *
      selQ (labW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
      listOp (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) =
      mono id (fun z => sgn (zquad (jpQ hw outerOf G m (listFn (routeBoth rt) z ∘ labW Lξ q L w R rt.k))
        (listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k))) := by
    rw [listOp_classical _ hcl_rev, listOp_classical _ hcl]
    unfold selQ
    rw [mono_mul_mono, mono_mul_mono]
    congr 1
    · funext z; exact listFn_reverse_apply _ z
    · funext z; simp [Function.comp_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hconj]
  unfold phOp
  apply mono_id_mul_congr
  intro z k hzk
  obtain ⟨hbL, hbR, hmid, hswL, henL, hswR, henR⟩ := hY z k hzk
  set a := grpOf (z ∘ labW Lξ q L w R rt.k) with hadef
  obtain ⟨hzL, hzR, hzOff⟩ := listFn_routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w)
    m rt hm hrt a z hbL hbR hmid hswL henL hswR henR
  have hlab : listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z ∘ labW Lξ q L w R rt.k =
      z ∘ labW Lξ q L w R rt.k :=
    funext fun i => hzOff _ (fun _ _ => by simp [bLW, labW, jpW, Wires.lab])
      (fun _ _ => by simp [bRW, labW, jpW, Wires.lab])
  rw [hlab]
  congr 1
  unfold jpQ jpFhat
  rw [zquad_blockQ]
  have hzL' : ∀ p : Fin (R * w),
      bv ((listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z ∘
        bankRegW Lξ q L w R rt.k ∘ Fin.castAdd (R * w)) p) =
      bv (listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z
        (bLW Lξ q L w R rt.k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := by
    intro p; simp only [Function.comp_apply, bankRegW_castAdd]
  have hzR' : ∀ p : Fin (R * w),
      bv ((listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z ∘
        bankRegW Lξ q L w R rt.k ∘ Fin.natAdd (R * w)) p) =
      bv (listFn (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt) z
        (bRW Lξ q L w R rt.k (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)) := by
    intro p; simp only [Function.comp_apply, bankRegW_natAdd]
  have hre : ∀ p : Fin R × Fin w,
      (∑ p' : Fin (R * w),
        BatchW.Fhat0 (oneTile (nEv q L) w hw) m
          (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k)))
          (finProdFinEquiv.symm (finProdFinEquiv p)) (finProdFinEquiv.symm p') *
          bv (listFn (routeBoth rt) z (bLW Lξ q L w R rt.k (finProdFinEquiv.symm (finProdFinEquiv p)).1
            (finProdFinEquiv.symm (finProdFinEquiv p)).2)) *
          bv (listFn (routeBoth rt) z (bRW Lξ q L w R rt.k (finProdFinEquiv.symm p').1
            (finProdFinEquiv.symm p').2))) =
      ∑ p' : Fin R × Fin w,
        BatchW.Fhat0 (oneTile (nEv q L) w hw) m
          (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) p p' *
          bv (listFn (routeBoth rt) z (bLW Lξ q L w R rt.k p.1 p.2)) *
          bv (listFn (routeBoth rt) z (bRW Lξ q L w R rt.k p'.1 p'.2)) := by
    intro p
    rw [Equiv.symm_apply_apply, ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p' _ => by rw [Equiv.symm_apply_apply]
  have hsum_eq :
      (∑ p : Fin (R * w), ∑ p' : Fin (R * w),
        BatchW.Fhat (oneTile (nEv q L) w hw) m
          (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) p p' *
          bv ((listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.castAdd (R * w)) p) *
          bv ((listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.natAdd (R * w)) p')) =
      ∑ p : Fin R × Fin w, ∑ p' : Fin R × Fin w,
        BatchW.Fhat0 (oneTile (nEv q L) w hw) m
          (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) p p' *
          bv (listFn (routeBoth rt) z (bLW Lξ q L w R rt.k p.1 p.2)) *
          bv (listFn (routeBoth rt) z (bRW Lξ q L w R rt.k p'.1 p'.2)) := by
    rw [← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (∑ p' : Fin (R * w),
            BatchW.Fhat (oneTile (nEv q L) w hw) m
              (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) (finProdFinEquiv p) p' *
              bv ((listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.castAdd (R * w)) (finProdFinEquiv p)) *
              bv ((listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.natAdd (R * w)) p'))
        = ∑ p' : Fin (R * w),
            BatchW.Fhat0 (oneTile (nEv q L) w hw) m
              (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k)))
              (finProdFinEquiv.symm (finProdFinEquiv p)) (finProdFinEquiv.symm p') *
              bv (listFn (routeBoth rt) z (bLW Lξ q L w R rt.k (finProdFinEquiv.symm (finProdFinEquiv p)).1
                (finProdFinEquiv.symm (finProdFinEquiv p)).2)) *
              bv (listFn (routeBoth rt) z (bRW Lξ q L w R rt.k (finProdFinEquiv.symm p').1
                (finProdFinEquiv.symm p').2)) := by
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [hzL', hzR']; rfl
      _ = _ := hre p
  show zbil (BatchW.Fhat (oneTile (nEv q L) w hw) m
        (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))))
        (listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.castAdd (R * w))
        (listFn (routeBoth rt) z ∘ bankRegW Lξ q L w R rt.k ∘ Fin.natAdd (R * w)) = _
  unfold zbil
  rw [hsum_eq]
  rw [BatchW.bank_phase (oneTile (nEv q L) w hw) m
    (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) hm a
    (fun p => bv (listFn (routeBoth rt) z (bLW Lξ q L w R rt.k p.1 p.2)))
    (fun p => bv (listFn (routeBoth rt) z (bRW Lξ q L w R rt.k p.1 p.2)))
    (fun e b => bv (z ((jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 (Fin.castAdd w b))))
    (fun e b => bv (z ((jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 (Fin.natAdd w b))))
    (fun p => hzL p.1 p.2) (fun p => hzR p.1 p.2)]
  have htile : ∀ (e : Fin (nEv q L)) (i j : Fin w),
      BatchW.tileOf (oneTile (nEv q L) w hw)
        (bankData (evE q L) G (outerOf (z ∘ labW Lξ q L w R rt.k))) a e i j =
      encVal (fun p => G (outerOf (z ∘ labW Lξ q L w R rt.k)) a p (evE q L e).1) (evE q L e).2 i j := by
    intro e i j
    simp only [BatchW.tileOf, oneTile, Equiv.ofBijective_apply, tileMat, Fin.val_zero, zero_mul,
      zero_add, i.isLt, j.isLt, and_self, dite_true, Fin.eta, bankData]
  simp_rw [htile]
  unfold Wires.jointPh jpData
  rw [← (evE q L).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k' _ => ?_
  simp only [Equiv.apply_symm_apply, zquad_blockQ, zbil, Function.comp_apply, hadef]
  rfl

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.records_coreFeed`. Records of `coreFeed`: consumes the pending parent phase state `|φ_{F̂}⟩` on `parW` and
applies `jointPh` on `sW` with record weights `teleWeights (R * w)`. -/
theorem records_coreFeed (hm : IsBank m) (hrt : BatchW.Tests m rt)
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))}
    (hCorr : ValidCorrLoader hw outerOf G m rt ldCorr)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (Y : Matrix (Bits (JPW Lξ q L w R rt.k)) Kc ℂ)
    (hY : ∀ z k, Y z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧
      (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
      (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
      (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
      (∀ s, z (swLW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enLW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ s, z (swRW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enRW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧
      z (cBitW Lξ q L w R rt.k) = false) :
    RecordsAre (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr)
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * Y)
      (phOp ((jpW Lξ q L w R rt.k).jointPh (jpData outerOf grpOf G)) * Y)
      1 (teleWeights (R * w)) := by
  set gs := routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt with hgs
  set P : Bits (JPW Lξ q L w R rt.k) → Prop := fun z =>
    (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧ z (cBitW Lξ q L w R rt.k) = false with hPdef
  set U : JPW Lξ q L w R rt.k → Prop := fun v =>
    (∃ r b, bLW Lξ q L w R rt.k r b = v) ∨ (∃ r b, bRW Lξ q L w R rt.k r b = v) ∨
    (∃ p, midW Lξ q L w R rt.k p = v) ∨
    (∃ e b, (jpW Lξ q L w R rt.k).sW (evE q L e).1 (evE q L e).2 b = v) ∨
    (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
    (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v) with hUdef
  have hFr : Frame gs U := routeBoth_frame (Lξ := Lξ) (q := q) (L := L) (w := w) rt
  have hFr_par : ∀ v, U v →
      (∀ i, v ≠ parW Lξ q L w R rt.k i) ∧ (∀ i, v ≠ labW Lξ q L w R rt.k i) ∧
      (∀ i, v ≠ cMaskW Lξ q L w R rt.k i) ∧ v ≠ cBitW Lξ q L w R rt.k := by
    rintro v (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩) <;>
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
      simp [bLW, bRW, midW, swLW, enLW, swRW, enRW, parW, labW, cMaskW, cBitW, jpW, Wires.sW,
        Wires.lab]
  have hc1 : listOp gs * selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) =
      selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) * listOp gs := by
    symm
    apply mono_id_comm_listOp hFr
    intro z z' hzz
    have e1 : z ∘ labW Lξ q L w R rt.k = z' ∘ labW Lξ q L w R rt.k :=
      funext fun i => hzz _ fun hv => (hFr_par _ hv).2.1 i rfl
    have e2 : z ∘ parW Lξ q L w R rt.k = z' ∘ parW Lξ q L w R rt.k :=
      funext fun i => hzz _ fun hv => (hFr_par _ hv).1 i rfl
    simp only [e1, e2]
  have hc2 : listOp gs * listOp (hReg (parW Lξ q L w R rt.k)) =
      listOp (hReg (parW Lξ q L w R rt.k)) * listOp gs := by
    apply listOp_comm_of_disjoint hFr (frame_hReg _)
    rintro v hv ⟨i, hi⟩
    exact (hFr_par _ hv).1 i hi.symm
  have hin : selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
      listOp (hReg (parW Lξ q L w R rt.k)) * (listOp gs * Y) =
      listOp gs * (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * Y) := by
    rw [← Matrix.mul_assoc (listOp gs), ← Matrix.mul_assoc (listOp gs), hc1,
      Matrix.mul_assoc _ (listOp gs), hc2]
    simp only [Matrix.mul_assoc]
  have hInd : Indep U (fun z : Bits (JPW Lξ q L w R rt.k) => z ∘ parW Lξ q L w R rt.k = bzero ∧ P z) := by
    intro z z' hzz
    have e1 : z ∘ parW Lξ q L w R rt.k = z' ∘ parW Lξ q L w R rt.k :=
      funext fun i => hzz _ fun hv => (hFr_par _ hv).1 i rfl
    have e2 : ∀ i, z (cMaskW Lξ q L w R rt.k i) = z' (cMaskW Lξ q L w R rt.k i) :=
      fun i => hzz _ fun hv => (hFr_par _ hv).2.2.1 i rfl
    have e3 : z (cBitW Lξ q L w R rt.k) = z' (cBitW Lξ q L w R rt.k) :=
      hzz _ fun hv => (hFr_par _ hv).2.2.2 rfl
    simp only [e1, hPdef, e2, e3]
  have hY' : ∀ z k, (listOp gs * Y) z k ≠ 0 → z ∘ parW Lξ q L w R rt.k = bzero ∧ P z :=
    supp_listOp_mul hFr hInd (fun z k hz => ⟨(hY z k hz).1, (hY z k hz).2.2.2.2.2.2.2.2.1,
      (hY z k hz).2.2.2.2.2.2.2.2.2⟩)
  have hcorr : CorrValid (wordCorr ldCorr (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
      (bankRegW Lξ q L w R rt.k)) (labW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k)
      (jpQ hw outerOf G m) P := by
    refine wordCorr_valid hCorr.classical fun s z hz => ?_
    obtain ⟨hm1, hb1⟩ := hCorr.loads s z hz.1 hz.2
    refine ⟨hm1, hb1, funext fun j => ?_⟩
    exact listFn_apply_of_not_target z (bankRegW Lξ q L w R rt.k j) fun g hg hv => by
      rcases hCorr.targets s g hg _ hv with ⟨i, hi⟩ | h0
      · by_cases hj : (j : ℕ) < R * w <;> simp [cMaskW, bankRegW, Fin.append, Fin.addCases, hj, bLW, bRW] at hi
      · by_cases hj : (j : ℕ) < R * w <;> simp [cBitW, bankRegW, Fin.append, Fin.addCases, hj, bLW, bRW] at h0
  have hmid := RecordsAre.feedWith feedWires_jp (jpQ hw outerOf G m) hcorr hY'
  have hpost := RecordsAre.seq_ofList (gs := gs.reverse) hmid
  have hall := RecordsAre.ofList_seq (gs := gs) (hpost.congr_in hin)
  refine hall.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  exact routeBoth_conj_selQ hw outerOf grpOf G m rt hm hrt Y (fun z k hz =>
    ⟨(hY z k hz).2.1, (hY z k hz).2.2.1, (hY z k hz).2.2.2.1, (hY z k hz).2.2.2.2.1,
     (hY z k hz).2.2.2.2.2.1, (hY z k hz).2.2.2.2.2.2.1, (hY z k hz).2.2.2.2.2.2.2.1⟩)

/-! ### Full Proposition 6.3 semantics -/

lemma h_le_R_of_isBank {M h R : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : IsBank m) (hM : 0 < M) : h ≤ R := by
  have hinj : Function.Injective (fun e : Fin h => (m ⟨0, hM⟩ e).1) := hm.left_inj ⟨0, hM⟩
  simpa using Fintype.card_le_of_injective _ hinj

/-- On rows with clean auxiliary registers, `ldPar ++ ldRt` preserves `lab`, `par`, `dst`,
and produces `Loaded`. -/
lemma listFn_load_spec
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    (z : Bits (JPW Lξ q L w R rt.k)) (hz : CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) :
    Loaded (Lξ := Lξ) (q := q) (L := L) (w := w) grpOf posOf m rt (listFn (ldPar ++ ldRt) z) ∧
    (∀ i, listFn (ldPar ++ ldRt) z (labW Lξ q L w R rt.k i) = z (labW Lξ q L w R rt.k i)) ∧
    (∀ i, listFn (ldPar ++ ldRt) z (parW Lξ q L w R rt.k i) = z (parW Lξ q L w R rt.k i)) ∧
    (∀ c d β, listFn (ldPar ++ ldRt) z (dstW Lξ q L w R rt.k c d β) =
      z (dstW Lξ q L w R rt.k c d β)) := by
  have hPar_off : ∀ v, (∀ p, (jpW Lξ q L w R rt.k).pI p ≠ v) → listFn ldPar z v = z v :=
    fun v hv => listFn_apply_of_not_target z v fun g hg htv =>
      let ⟨p, hp⟩ := hPar.targets g hg v htv; hv p hp
  have hRt_off : ∀ y v,
      (∀ s, swLW Lξ q L w R rt.k s ≠ v) → (∀ r l, enLW Lξ q L w R rt.k r l ≠ v) →
      (∀ s, swRW Lξ q L w R rt.k s ≠ v) → (∀ r l, enRW Lξ q L w R rt.k r l ≠ v) →
      listFn ldRt y v = y v :=
    fun y v h1 h2 h3 h4 => listFn_apply_of_not_target y v fun g hg htv => by
      rcases hRt.targets g hg v htv with ⟨s, hs⟩ | ⟨r, l, hrl⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩
      · exact h1 s hs
      · exact h2 r l hrl
      · exact h3 s hs
      · exact h4 r l hrl
  set z₁ := listFn ldPar z with hz₁
  have hlab1 : z₁ ∘ labW Lξ q L w R rt.k = z ∘ labW Lξ q L w R rt.k :=
    funext fun i => hPar_off _ fun p => (jpW Lξ q L w R rt.k).ne_of (by simp)
  have hlab2 : listFn (ldPar ++ ldRt) z ∘ labW Lξ q L w R rt.k = z ∘ labW Lξ q L w R rt.k := by
    funext i
    rw [Function.comp_apply, listFn_append, Function.comp_apply, ← hz₁,
      hRt_off z₁ _ (fun _ => by simp [swLW, labW, jpW, Wires.lab])
        (fun _ _ => by simp [enLW, labW, jpW, Wires.lab])
        (fun _ => by simp [swRW, labW, jpW, Wires.lab])
        (fun _ _ => by simp [enRW, labW, jpW, Wires.lab])]
    exact congrFun hlab1 i
  have hrt_res := hRt.loads z₁
    (fun s => by rw [hPar_off _ (fun _ => by simp [jpW, Wires.pI, swLW])]; exact hz.2.2.2.2.2.1 s)
    (fun r l => by rw [hPar_off _ (fun _ => by simp [jpW, Wires.pI, enLW])]; exact hz.2.2.2.2.2.2.1 r l)
    (fun s => by rw [hPar_off _ (fun _ => by simp [jpW, Wires.pI, swRW])]; exact hz.2.2.2.2.2.2.2.1 s)
    (fun r l => by rw [hPar_off _ (fun _ => by simp [jpW, Wires.pI, enRW])]; exact hz.2.2.2.2.2.2.2.2.1 r l)
  rw [hlab1] at hrt_res
  have hOffAll : ∀ v, (∀ p, (jpW Lξ q L w R rt.k).pI p ≠ v) →
      (∀ s, swLW Lξ q L w R rt.k s ≠ v) → (∀ r l, enLW Lξ q L w R rt.k r l ≠ v) →
      (∀ s, swRW Lξ q L w R rt.k s ≠ v) → (∀ r l, enRW Lξ q L w R rt.k r l ≠ v) →
      listFn (ldPar ++ ldRt) z v = z v := by
    intro v h0 h1 h2 h3 h4
    rw [listFn_append, Function.comp_apply, ← hz₁, hRt_off z₁ v h1 h2 h3 h4, hPar_off v h0]
  refine ⟨⟨⟨fun a => ?_, fun b => ?_, fun p => ?_, fun p => ?_, fun c k' β => ?_⟩,
      fun p => ?_, fun r b => ?_, fun r b => ?_, fun p => ?_,
      fun s => ?_, fun r l => ?_, fun s => ?_, fun r l => ?_, fun i => ?_, ?_⟩,
      fun i => congrFun hlab2 i, fun i => ?_, fun c d β => ?_⟩
  · rw [hOffAll ((jpW Lξ q L w R rt.k).rF a) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp))
      (fun _ => by simp [swLW, jpW, Wires.rF]) (fun _ _ => by simp [enLW, jpW, Wires.rF])
      (fun _ => by simp [swRW, jpW, Wires.rF]) (fun _ _ => by simp [enRW, jpW, Wires.rF])]
    exact hz.1.1 a
  · rw [hOffAll ((jpW Lξ q L w R rt.k).cF b) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp))
      (fun _ => by simp [swLW, jpW, Wires.cF]) (fun _ _ => by simp [enLW, jpW, Wires.cF])
      (fun _ => by simp [swRW, jpW, Wires.cF]) (fun _ _ => by simp [enRW, jpW, Wires.cF])]
    exact hz.1.2.1 b
  · rw [hOffAll ((jpW Lξ q L w R rt.k).t1 p) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp))
      (fun _ => by simp [swLW, jpW, Wires.t1]) (fun _ _ => by simp [enLW, jpW, Wires.t1])
      (fun _ => by simp [swRW, jpW, Wires.t1]) (fun _ _ => by simp [enRW, jpW, Wires.t1])]
    exact hz.1.2.2.1 p
  · rw [hOffAll ((jpW Lξ q L w R rt.k).t2 p) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp))
      (fun _ => by simp [swLW, jpW, Wires.t2]) (fun _ _ => by simp [enLW, jpW, Wires.t2])
      (fun _ => by simp [swRW, jpW, Wires.t2]) (fun _ _ => by simp [enRW, jpW, Wires.t2])]
    exact hz.1.2.2.2.1 p
  · rw [hOffAll ((jpW Lξ q L w R rt.k).sW c k' β) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp))
      (fun _ => by simp [swLW, jpW, Wires.sW]) (fun _ _ => by simp [enLW, jpW, Wires.sW])
      (fun _ => by simp [swRW, jpW, Wires.sW]) (fun _ _ => by simp [enRW, jpW, Wires.sW])]
    exact hz.1.2.2.2.2 c k' β
  · rw [hlab2, listFn_append, Function.comp_apply, ← hz₁,
      hRt_off z₁ _ (fun _ => by simp [swLW, jpW, Wires.pI])
        (fun _ _ => by simp [enLW, jpW, Wires.pI])
        (fun _ => by simp [swRW, jpW, Wires.pI])
        (fun _ _ => by simp [enRW, jpW, Wires.pI]),
      hz₁]
    exact hPar.loads z hz.2.1 p
  · rw [hOffAll (bLW Lξ q L w R rt.k r b) (fun _ => by simp [jpW, Wires.pI, bLW])
      (fun _ => by simp [swLW, bLW]) (fun _ _ => by simp [enLW, bLW])
      (fun _ => by simp [swRW, bLW]) (fun _ _ => by simp [enRW, bLW])]
    exact hz.2.2.1 r b
  · rw [hOffAll (bRW Lξ q L w R rt.k r b) (fun _ => by simp [jpW, Wires.pI, bRW])
      (fun _ => by simp [swLW, bRW]) (fun _ _ => by simp [enLW, bRW])
      (fun _ => by simp [swRW, bRW]) (fun _ _ => by simp [enRW, bRW])]
    exact hz.2.2.2.1 r b
  · rw [hOffAll (midW Lξ q L w R rt.k p) (fun _ => by simp [jpW, Wires.pI, midW])
      (fun _ => by simp [swLW, midW]) (fun _ _ => by simp [enLW, midW])
      (fun _ => by simp [swRW, midW]) (fun _ _ => by simp [enRW, midW])]
    exact hz.2.2.2.2.1 p
  · rw [hlab2, listFn_append, Function.comp_apply, ← hz₁]; exact hrt_res.1 s
  · rw [hlab2, listFn_append, Function.comp_apply, ← hz₁]; exact hrt_res.2.1 r l
  · rw [hlab2, listFn_append, Function.comp_apply, ← hz₁]; exact hrt_res.2.2.1 s
  · rw [hlab2, listFn_append, Function.comp_apply, ← hz₁]; exact hrt_res.2.2.2 r l
  · rw [hOffAll (cMaskW Lξ q L w R rt.k i) (fun _ => by simp [jpW, Wires.pI, cMaskW])
      (fun _ => by simp [swLW, cMaskW]) (fun _ _ => by simp [enLW, cMaskW])
      (fun _ => by simp [swRW, cMaskW]) (fun _ _ => by simp [enRW, cMaskW])]
    exact hz.2.2.2.2.2.2.2.2.2.1 i
  · rw [hOffAll (cBitW Lξ q L w R rt.k) (fun _ => by simp [jpW, Wires.pI, cBitW])
      (fun _ => by simp [swLW, cBitW]) (fun _ _ => by simp [enLW, cBitW])
      (fun _ => by simp [swRW, cBitW]) (fun _ _ => by simp [enRW, cBitW])]
    exact hz.2.2.2.2.2.2.2.2.2.2
  · exact hOffAll (parW Lξ q L w R rt.k i) (fun _ => by simp [jpW, Wires.pI, parW])
      (fun _ => by simp [swLW, parW]) (fun _ _ => by simp [enLW, parW])
      (fun _ => by simp [swRW, parW]) (fun _ _ => by simp [enRW, parW])
  · exact hOffAll (dstW Lξ q L w R rt.k c d β) (fun _ => (jpW Lξ q L w R rt.k).ne_of (by simp [dstW]))
      (fun _ => by simp [swLW, dstW, jpW, Wires.yW])
      (fun _ _ => by simp [enLW, dstW, jpW, Wires.yW])
      (fun _ => by simp [swRW, dstW, jpW, Wires.yW])
      (fun _ _ => by simp [enRW, dstW, jpW, Wires.yW])

/-- The `3 L` prepared phase states on `dstW` for the selected program `ξ`:
`phOp destPh * H_{dst} = ∏_{τ, d} (D_{F_{ξ,τ}} H_{dst(τ, d)})` (Eq. (176)). -/
noncomputable def outPhaseStates : Op (JPW Lξ q L w R rt.k) :=
  phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
      zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labW Lξ q L w R rt.k) τ))
        (z ∘ dstW Lξ q L w R rt.k τ d)) *
    listOp (jpW Lξ q L w R rt.k).hY

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.records_jpCirc`. Exact record semantics of `jpCirc`: takes `|ξ⟩ |φ_{F̂}⟩ |0⟩^{⊗ 6 w L}` to
`|ξ⟩ |0⟩^{⊗ 2 R w} ⊗_{τ=1}^L |φ_{F_{ξ,τ}}⟩^{⊗ 3}` with amplitude `2^{-R w}` per outcome,
resetting `parW` and restoring all auxiliary qubits to `0`. -/
theorem records_jpCirc (hm : IsBank m) (hrt : BatchW.Tests m rt)
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    (hCorr : ValidCorrLoader hw outerOf G m rt ldCorr)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (JPW Lξ q L w R rt.k)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧ CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) :
    RecordsAre (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₀)
      (outPhaseStates outerOf grpOf posOf G rt * E₀)
      1 (teleWeights (R * w)) := by
  set ld := ldPar ++ ldRt with hlddef
  have hcl : ∀ g ∈ ld, Classical g := fun g hg => by
    rcases List.mem_append.1 hg with h1 | h2
    · exact hPar.classical g h1
    · exact hRt.classical g h2
  have hld_tgt : ∀ g ∈ ld, ∀ v ∈ g.targets,
      (∃ p, (jpW Lξ q L w R rt.k).pI p = v) ∨
      (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
      (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v) := by
    intro g hg v hv
    rcases List.mem_append.1 hg with h1 | h2
    · exact Or.inl (hPar.targets g h1 v hv)
    · exact Or.inr (hRt.targets g h2 v hv)
  have hld_lab : ∀ z i, listFn ld z (labW Lξ q L w R rt.k i) = z (labW Lξ q L w R rt.k i) :=
    fun z i => listFn_apply_of_not_target z (labW Lξ q L w R rt.k i) fun g hg hv => by
      rcases hld_tgt g hg _ hv with ⟨p, hp⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩
      · exact (jpW Lξ q L w R rt.k).ne_of (by simp) hp
      · simp [swLW, labW, jpW, Wires.lab] at hs
      · simp [enLW, labW, jpW, Wires.lab] at hrl
      · simp [swRW, labW, jpW, Wires.lab] at hs
      · simp [enRW, labW, jpW, Wires.lab] at hrl
  have hld_par : ∀ z i, listFn ld z (parW Lξ q L w R rt.k i) = z (parW Lξ q L w R rt.k i) :=
    fun z i => listFn_apply_of_not_target z (parW Lξ q L w R rt.k i) fun g hg hv => by
      rcases hld_tgt g hg _ hv with ⟨p, hp⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩
      · simp [jpW, Wires.pI, parW] at hp
      · simp [swLW, parW] at hs
      · simp [enLW, parW] at hrl
      · simp [swRW, parW] at hs
      · simp [enRW, parW] at hrl
  have hld_dst : ∀ z c d β, listFn ld z (dstW Lξ q L w R rt.k c d β) =
      z (dstW Lξ q L w R rt.k c d β) :=
    fun z c d β => listFn_apply_of_not_target z (dstW Lξ q L w R rt.k c d β) fun g hg hv => by
      rcases hld_tgt g hg _ hv with ⟨p, hp⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩ | ⟨s, hs⟩ | ⟨r, l, hrl⟩
      · exact (jpW Lξ q L w R rt.k).ne_of (by simp [dstW]) hp
      · simp [swLW, dstW, jpW, Wires.yW] at hs
      · simp [enLW, dstW, jpW, Wires.yW] at hrl
      · simp [swRW, dstW, jpW, Wires.yW] at hs
      · simp [enRW, dstW, jpW, Wires.yW] at hrl
  have hld_frame : Frame ld (fun v => (∃ i, labW Lξ q L w R rt.k i = v) ∨
      (∃ p, (jpW Lξ q L w R rt.k).pI p = v) ∨
      (∃ s, swLW Lξ q L w R rt.k s = v) ∨ (∃ r l, enLW Lξ q L w R rt.k r l = v) ∨
      (∃ s, swRW Lξ q L w R rt.k s = v) ∨ (∃ r l, enRW Lξ q L w R rt.k r l = v)) := by
    intro g hg v hv
    rcases List.mem_append.1 hg with h1 | h2
    · rcases hPar.frame g h1 v hv with hL | hP
      · exact Or.inl hL
      · exact Or.inr (Or.inl hP)
    · rcases hRt.frame g h2 v hv with hL | hR
      · exact Or.inl hL
      · exact Or.inr (Or.inr hR)
  have hld_hPar_comm : listOp ld * listOp (hReg (parW Lξ q L w R rt.k)) =
      listOp (hReg (parW Lξ q L w R rt.k)) * listOp ld := by
    apply listOp_comm_of_disjoint hld_frame (frame_hReg _)
    rintro v (⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨s, rfl⟩ | ⟨r, l, rfl⟩ | ⟨s, rfl⟩ | ⟨r, l, rfl⟩) ⟨j, hj⟩
    · simp [labW, jpW, Wires.lab, parW] at hj
    · simp [jpW, Wires.pI, parW] at hj
    · simp [swLW, parW] at hj
    · simp [enLW, parW] at hj
    · simp [swRW, parW] at hj
    · simp [enRW, parW] at hj
  have hld_selQ_comm : listOp ld * selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) =
      selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) * listOp ld := by
    rw [listOp_classical _ hcl]
    unfold selQ
    rw [mono_mul_mono, mono_mul_mono]
    congr 1
    funext z
    have e1 : listFn ld z ∘ labW Lξ q L w R rt.k = z ∘ labW Lξ q L w R rt.k := funext (hld_lab z)
    have e2 : listFn ld z ∘ parW Lξ q L w R rt.k = z ∘ parW Lξ q L w R rt.k := funext (hld_par z)
    simp only [Function.comp_apply, id, e1, e2, mul_one, one_mul]
  -- Support of E₁ = listOp ld * E₀
  set E₁ := listOp ld * E₀ with hE₁def
  have hE₁ : ∀ z k, E₁ z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧
      Loaded (Lξ := Lξ) (q := q) (L := L) (w := w) grpOf posOf m rt z := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl hz
    obtain ⟨hpar0, hcl0⟩ := hE z₀ k hz₀
    obtain ⟨hL, -, hP, -⟩ := listFn_load_spec grpOf posOf m rt hPar hRt z₀ hcl0
    exact ⟨funext fun i => by rw [Function.comp_apply, hP i]; exact congrFun hpar0 i, hL⟩
  -- Apply Wires.records_states_change to E₁
  set W := jpW Lξ q L w R rt.k
  have hW_E₁ : ∀ z k, E₁ z k ≠ 0 → W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s) :=
    fun z k hz => ⟨(hE₁ z k hz).2.1, posOf (z ∘ labW Lξ q L w R rt.k), (hE₁ z k hz).2.2.1⟩
  have hInd_fwd : Indep W.Own (fun z => z ∘ parW Lξ q L w R rt.k = bzero ∧
      (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
      (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
      (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
      (∀ s, z (swLW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enLW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ s, z (swRW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enRW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧
      z (cBitW Lξ q L w R rt.k) = false) := by
    intro z z' hzz
    have eLab : z ∘ labW Lξ q L w R rt.k = z' ∘ labW Lξ q L w R rt.k :=
      funext fun i => hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
    have ePar : z ∘ parW Lξ q L w R rt.k = z' ∘ parW Lξ q L w R rt.k :=
      funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, parW] at ha
    have ebL : ∀ r b, z (bLW Lξ q L w R rt.k r b) = z' (bLW Lξ q L w R rt.k r b) :=
      fun r b => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, bLW] at ha
    have ebR : ∀ r b, z (bRW Lξ q L w R rt.k r b) = z' (bRW Lξ q L w R rt.k r b) :=
      fun r b => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, bRW] at ha
    have emid : ∀ p, z (midW Lξ q L w R rt.k p) = z' (midW Lξ q L w R rt.k p) :=
      fun p => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, midW] at ha
    have eswL : ∀ s, z (swLW Lξ q L w R rt.k s) = z' (swLW Lξ q L w R rt.k s) :=
      fun s => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, swLW] at ha
    have eenL : ∀ r l, z (enLW Lξ q L w R rt.k r l) = z' (enLW Lξ q L w R rt.k r l) :=
      fun r l => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, enLW] at ha
    have eswR : ∀ s, z (swRW Lξ q L w R rt.k s) = z' (swRW Lξ q L w R rt.k s) :=
      fun s => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, swRW] at ha
    have eenR : ∀ r l, z (enRW Lξ q L w R rt.k r l) = z' (enRW Lξ q L w R rt.k r l) :=
      fun r l => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, enRW] at ha
    have ecM : ∀ i, z (cMaskW Lξ q L w R rt.k i) = z' (cMaskW Lξ q L w R rt.k i) :=
      fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, cMaskW] at ha
    have ecB : z (cBitW Lξ q L w R rt.k) = z' (cBitW Lξ q L w R rt.k) :=
      hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, cBitW] at ha
    simp only [eLab, ePar, ebL, ebR, emid, eswL, eenL, eswR, eenR, ecM, ecB]
  have hY_core : ∀ z k, (listOp W.fwd * (listOp W.hY * E₁)) z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧
      (∀ r b, z (bLW Lξ q L w R rt.k r b) = false) ∧
      (∀ r b, z (bRW Lξ q L w R rt.k r b) = false) ∧
      (∀ p, z (midW Lξ q L w R rt.k p) = false) ∧
      (∀ s, z (swLW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enLW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstL m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ s, z (swRW Lξ q L w R rt.k s) =
        rt.swSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) s) ∧
      (∀ r l, z (enRW Lξ q L w R rt.k r l) =
        rt.enSet (BatchW.lstR m (grpOf (z ∘ labW Lξ q L w R rt.k))) r l) ∧
      (∀ i, z (cMaskW Lξ q L w R rt.k i) = false) ∧
      z (cBitW Lξ q L w R rt.k) = false :=
    supp_listOp_mul W.fwd_frame hInd_fwd
      (supp_listOp_mul W.hY_frame hInd_fwd fun z k hz =>
        let h := hE₁ z k hz
        ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2⟩)
  have hcore := records_coreFeed hw outerOf grpOf G m rt hm hrt hCorr
    (listOp W.fwd * (listOp W.hY * E₁)) hY_core
  -- Commute parent pending state past W.fwd and W.hY
  have hcomm_par : listOp W.fwd * (listOp W.hY *
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₁)) =
      selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * (listOp W.fwd * (listOp W.hY * E₁)) := by
    have hcomm_own : ∀ {gs : List (Gate (JPW Lξ q L w R rt.k))}, Frame gs W.Own →
        listOp gs * (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
          listOp (hReg (parW Lξ q L w R rt.k))) =
        selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
          listOp (hReg (parW Lξ q L w R rt.k)) * listOp gs := by
      intro gs hgs
      have ha : listOp gs * selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) =
          selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) * listOp gs := by
        unfold selQ
        refine (mono_id_comm_listOp hgs ?_).symm
        intro z z' hzz
        have hl : z ∘ labW Lξ q L w R rt.k = z' ∘ labW Lξ q L w R rt.k :=
          funext fun i => hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
        have hr : z ∘ parW Lξ q L w R rt.k = z' ∘ parW Lξ q L w R rt.k :=
          funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpW, parW] at ha
        simp only [hl, hr]
      have hb : listOp gs * listOp (hReg (parW Lξ q L w R rt.k)) =
          listOp (hReg (parW Lξ q L w R rt.k)) * listOp gs :=
        listOp_comm_of_disjoint hgs (frame_hReg _) fun v ⟨a, ha⟩ ⟨i, hi⟩ => by
          have : parW Lξ q L w R rt.k i = W.e (.inr a) := hi.trans ha.symm
          simp [W, jpW, parW] at this
      rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb, ← Matrix.mul_assoc]
    have h1 := hcomm_own W.hY_frame
    have h2 := hcomm_own W.fwd_frame
    rw [← Matrix.mul_assoc (listOp W.hY), h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (listOp W.fwd), h2, Matrix.mul_assoc]
  have hsup := W.records_states_change (jpData outerOf grpOf G) hW_E₁
    (hcore.congr_in hcomm_par.symm)
  -- Wrap with ld and ld.reverse
  unfold jpCirc
  apply RecordsAre.ofList_seq
  have hin_ld : selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
      listOp (hReg (parW Lξ q L w R rt.k)) * E₁ =
      listOp ld * (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₀) := by
    rw [hE₁def, ← Matrix.mul_assoc (listOp ld), ← Matrix.mul_assoc (listOp ld), hld_selQ_comm,
      Matrix.mul_assoc _ (listOp ld), hld_hPar_comm]
    simp only [Matrix.mul_assoc]
  have hseq := RecordsAre.seq_ofList (gs := ld.reverse) (hsup.congr_in hin_ld)
  refine hseq.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  -- Simplify listOp ld.reverse * (phOp (W.destPh ...) * (listOp W.hY * (listOp ld * E₀)))
  have hcomm_hY : listOp W.hY * listOp ld = listOp ld * listOp W.hY := by
    symm
    apply listOp_comm_of_disjoint hld_frame W.frame_hY
    rintro v (⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨s, rfl⟩ | ⟨r, l, rfl⟩ | ⟨s, rfl⟩ | ⟨r, l, rfl⟩) ⟨c, d, β, hβ⟩
    · exact W.ne_of (by simp) hβ.symm
    · exact W.ne_of (by simp) hβ.symm
    · simp [swLW, W, jpW, Wires.yW] at hβ
    · simp [enLW, W, jpW, Wires.yW] at hβ
    · simp [swRW, W, jpW, Wires.yW] at hβ
    · simp [enRW, W, jpW, Wires.yW] at hβ
  have hdest_eq : phOp (W.destPh (jpData outerOf grpOf G)) * (listOp W.hY * E₁) =
      phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
        zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labW Lξ q L w R rt.k) τ))
          (z ∘ dstW Lξ q L w R rt.k τ d)) * (listOp W.hY * E₁) := by
    unfold phOp
    apply mono_id_mul_congr
    intro z k hzk
    have hpI : ∀ p, z (W.pI p) = decide (p = posOf (z ∘ labW Lξ q L w R rt.k)) := by
      have h := supp_listOp_mul W.frame_hY
        (fun z₁ z₂ hzz => by
          have ep : ∀ p, z₁ ((jpW Lξ q L w R rt.k).pI p) = z₂ ((jpW Lξ q L w R rt.k).pI p) :=
            fun p => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
          have el : z₁ ∘ labW Lξ q L w R rt.k = z₂ ∘ labW Lξ q L w R rt.k :=
            funext fun i => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
          simp only [ep, el])
        (fun z' k' hz' => (hE₁ z' k' hz').2.2.1) z k hzk
      exact h
    congr 1
    unfold Wires.destPh jpData selMat
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (posOf (z ∘ labW Lξ q L w R rt.k))]
    · rw [hpI, decide_eq_true rfl, bv_true, one_mul]; rfl
    · intro p _ hp
      rw [hpI p, decide_eq_false hp, bv_false, zero_mul]
    · simp
  rw [hdest_eq, hE₁def, ← Matrix.mul_assoc (listOp W.hY), hcomm_hY, Matrix.mul_assoc (listOp ld)]
  -- Commute phOp past listOp ld.reverse and cancel ld.reverse * ld
  have hcl_ld_rev : ∀ g ∈ ld.reverse, Classical g := fun g hg => hcl g (List.mem_reverse.1 hg)
  have hcomm_ph : listOp ld.reverse *
      phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
        zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labW Lξ q L w R rt.k) τ))
          (z ∘ dstW Lξ q L w R rt.k τ d)) * listOp ld =
      phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
        zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labW Lξ q L w R rt.k) τ))
          (z ∘ dstW Lξ q L w R rt.k τ d)) := by
    rw [listOp_classical _ hcl_ld_rev, listOp_classical _ hcl]
    unfold phOp
    rw [mono_mul_mono, mono_mul_mono]
    congr 1
    · funext z; exact listFn_reverse_apply _ z
    · funext z
      have e1 : listFn ld z ∘ labW Lξ q L w R rt.k = z ∘ labW Lξ q L w R rt.k := funext (hld_lab z)
      have e2 : ∀ τ d, listFn ld z ∘ dstW Lξ q L w R rt.k τ d = z ∘ dstW Lξ q L w R rt.k τ d :=
        fun τ d => funext (hld_dst z τ d)
      simp only [Function.comp_apply, id, e1, e2, mul_one, one_mul]
  rw [← Matrix.mul_assoc (listOp ld.reverse), ← Matrix.mul_assoc _ (listOp ld), hcomm_ph]
  unfold outPhaseStates
  rw [Matrix.mul_assoc]

/-! ### `O(R w)` gate, Toffoli, auxiliary-qubit, and instruction-bit bounds -/

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.noT_jpCirc`. `jpCirc` uses no `T` or `T†` gates (so `Circ.legal jpCirc` is elementary with identical
records, no additional Toffoli gates, and at most `3×` as many elementary operations). -/
lemma noT_jpCirc
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    (hCorr : ValidCorrLoader hw outerOf G m rt ldCorr) :
    (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr).NoT := by
  have hldN : ∀ g ∈ ldPar ++ ldRt, g.NoT := fun g hg => by
    rcases List.mem_append.1 hg with h1 | h2
    · exact (hPar.elem g h1).noT
    · exact (hRt.elem g h2).noT
  have hfeedN : (Circ.feedWith (parW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k)
      (Circ.wordCorr ldCorr (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
        (bankRegW Lξ q L w R rt.k))).NoT := by
    unfold Circ.feedWith
    refine (Circ.noT_ofList fun g hg => ?_).seq
      (Circ.noT_measRegReset _ _ _ fun s => Circ.noT_ofList fun g hg => ?_)
    · simp only [Circ.cxReg, List.map_map, List.mem_map] at hg
      obtain ⟨i, -, rfl⟩ := hg
      trivial
    · simp only [Circ.wordCorr, Circ.wordApply, List.mem_append, List.mem_reverse, List.mem_map,
        List.mem_singleton] at hg
      rcases hg with ((hg | (⟨k', -, rfl⟩ | rfl)) | hg)
      · exact (hCorr.elem s g hg).noT
      · trivial
      · trivial
      · exact (hCorr.elem s g hg).noT
  have hcoreN : (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr).NoT :=
    (Circ.noT_ofList fun g hg => (routeBoth_elem rt g hg).noT).seq
      (hfeedN.seq (Circ.noT_ofList fun g hg => (routeBoth_elem rt g (List.mem_reverse.1 hg)).noT))
  have hYN : (Circ.ofList (jpW Lξ q L w R rt.k).hY).NoT :=
    Circ.noT_ofList fun g hg => by
      obtain ⟨v, rfl⟩ := (jpW Lξ q L w R rt.k).hY_gates g hg
      trivial
  have hWN : ((jpW Lξ q L w R rt.k).circ (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr)).NoT :=
    (Circ.noT_ofList fun g hg => ((jpW Lξ q L w R rt.k).fwd_classical g hg).noT).seq
      (hcoreN.seq (Circ.noT_ofList fun g hg =>
        ((jpW Lξ q L w R rt.k).fwd_classical g (List.mem_reverse.1 hg)).noT))
  unfold jpCirc
  exact (Circ.noT_ofList hldN).seq
    ((hYN.seq hWN).seq (Circ.noT_ofList fun g hg => hldN g (List.mem_reverse.1 hg)))

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.elem_legal_jpCirc`. Elementary-circuit property of `Circ.legal jpCirc`. -/
lemma elem_legal_jpCirc
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    (hCorr : ValidCorrLoader hw outerOf G m rt ldCorr) :
    (Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)).Elem :=
  Circ.elem_legal (noT_jpCirc hw outerOf grpOf posOf G m rt hPar hRt hCorr)

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.prop53_joint_preparation`. **Proposition 6.3 (`prop:joint-preparation`)**: coherent preparation of the `3 L` phase states
from one packed parent phase state `|φ_{F̂}⟩` of width `R w`, with:
1. exact record semantics (`RecordsAre` with `teleWeights (R * w)`, amplitude `2^{-R w}` per outcome),
   parent reset to `0`, and all auxiliary qubits restored to `0`;
2. elementary circuit (`Elem`);
3. explicit `O(R w)` core Toffoli and operation counts apart from reading/erasing the `O(R w)`
   instruction bits (`ldPar`, `ldRt`, `ldCorr`);
4. explicit `O(R w)` auxiliary qubits (even including all instruction-bit registers) and `O(R w)`
   instruction bits read and erased. -/
theorem prop53_joint_preparation
    (hM : 0 < M) (hq : 0 < q) (hL : 0 < L) {c_rt : ℕ}
    (hm : IsBank m) (hrt : BatchW.Tests m rt)
    (hk1 : rt.k * 2 ^ rt.k ≤ c_rt * R) (hk2 : 2 ^ rt.k ≤ c_rt * R)
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    (hCorr : ValidCorrLoader hw outerOf G m rt ldCorr)
    {B_c T_c : ℕ}
    (hBc : ∀ s, (ldCorr s).length ≤ B_c)
    (hTc : ∀ s, ((ldCorr s).map Gate.tof).sum ≤ T_c)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (JPW Lξ q L w R rt.k)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧ CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) :
    let c := Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)
    nEv q L ≤ R ∧
    RecordsAre c
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₀)
      (outPhaseStates outerOf grpOf posOf G rt * E₀)
      1 (teleWeights (R * w)) ∧
    (∀ z k, (outPhaseStates outerOf grpOf posOf G rt * E₀) z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧ CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) ∧
    c.Elem ∧
    c.tofCount ≤ (24 + 8 * c_rt) * (R * w) +
      2 * ((ldPar.map Gate.tof).sum + (ldRt.map Gate.tof).sum + T_c) ∧
    c.opCount ≤ (177 + 72 * c_rt) * (R * w) +
      6 * (ldPar.length + ldRt.length + B_c) ∧
    auxQubits q L w R rt.k ≤ (16 + 3 * c_rt) * (R * w) ∧
    instrBits q w R rt.k ≤ (10 + 2 * c_rt) * (R * w) := by
  have hhR : nEv q L ≤ R := h_le_R_of_isBank hm hM
  have h1R : 1 ≤ R := by
    have : 1 ≤ nEv q L := by unfold nEv; nlinarith
    omega
  have hqR : q * q + 2 * q ≤ R := by
    have hq1 : 1 * (q * q + (q + q)) ≤ L * (q * q + (q + q)) := Nat.mul_le_mul_right _ hL
    unfold nEv at hhR
    omega
  have hLR : L ≤ R := by
    have hq3 : 1 ≤ q * q + (q + q) := by nlinarith
    have h1 : L * 1 ≤ L * (q * q + (q + q)) := Nat.mul_le_mul_left _ hq3
    unfold nEv at hhR
    omega
  have hR_le_Rw : R ≤ R * w := Nat.le_mul_of_pos_right R hw
  have h1_le_Rw : 1 ≤ R * w := le_trans h1R hR_le_Rw
  have hrec := RecordsAre.legal_iff.2
    (records_jpCirc hw outerOf grpOf posOf G m rt hm hrt hPar hRt hCorr hE)
  have helem := elem_legal_jpCirc hw outerOf grpOf posOf G m rt hPar hRt hCorr
  -- Output support: parW = 0 and CleanAux preserved by outPhaseStates
  have hout : ∀ z k, (outPhaseStates outerOf grpOf posOf G rt * E₀) z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧ CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z := by
    intro z k hz
    unfold outPhaseStates at hz
    rw [Matrix.mul_assoc] at hz
    have hInd_hY : Indep (fun v => ∃ c d β, (jpW Lξ q L w R rt.k).yW c d β = v)
        (fun z => z ∘ parW Lξ q L w R rt.k = bzero ∧
          CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) := by
      intro z₁ z₂ hzz
      have ePar : z₁ ∘ parW Lξ q L w R rt.k = z₂ ∘ parW Lξ q L w R rt.k :=
        funext fun i => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, parW] at hβ
      have eClean : (jpW Lξ q L w R rt.k).Clean z₁ ↔ (jpW Lξ q L w R rt.k).Clean z₂ := by
        have erF : ∀ a, z₁ ((jpW Lξ q L w R rt.k).rF a) = z₂ ((jpW Lξ q L w R rt.k).rF a) :=
          fun a => hzz _ fun ⟨c, d, β, hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
        have ecF : ∀ b, z₁ ((jpW Lξ q L w R rt.k).cF b) = z₂ ((jpW Lξ q L w R rt.k).cF b) :=
          fun b => hzz _ fun ⟨c, d, β, hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
        have et1 : ∀ p, z₁ ((jpW Lξ q L w R rt.k).t1 p) = z₂ ((jpW Lξ q L w R rt.k).t1 p) :=
          fun p => hzz _ fun ⟨c, d, β, hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
        have et2 : ∀ p, z₁ ((jpW Lξ q L w R rt.k).t2 p) = z₂ ((jpW Lξ q L w R rt.k).t2 p) :=
          fun p => hzz _ fun ⟨c, d, β, hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
        have esW : ∀ c k' β, z₁ ((jpW Lξ q L w R rt.k).sW c k' β) =
            z₂ ((jpW Lξ q L w R rt.k).sW c k' β) :=
          fun c k' β => hzz _ fun ⟨c', d, β', hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
        simp only [Wires.Clean, erF, ecF, et1, et2, esW]
      have epI : ∀ p, z₁ ((jpW Lξ q L w R rt.k).pI p) = z₂ ((jpW Lξ q L w R rt.k).pI p) :=
        fun p => hzz _ fun ⟨c, d, β, hβ⟩ => (jpW Lξ q L w R rt.k).ne_of (by simp) hβ
      have ebL : ∀ r b, z₁ (bLW Lξ q L w R rt.k r b) = z₂ (bLW Lξ q L w R rt.k r b) :=
        fun r b => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, bLW] at hβ
      have ebR : ∀ r b, z₁ (bRW Lξ q L w R rt.k r b) = z₂ (bRW Lξ q L w R rt.k r b) :=
        fun r b => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, bRW] at hβ
      have emid : ∀ p, z₁ (midW Lξ q L w R rt.k p) = z₂ (midW Lξ q L w R rt.k p) :=
        fun p => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, midW] at hβ
      have eswL : ∀ s, z₁ (swLW Lξ q L w R rt.k s) = z₂ (swLW Lξ q L w R rt.k s) :=
        fun s => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, swLW] at hβ
      have eenL : ∀ r l, z₁ (enLW Lξ q L w R rt.k r l) = z₂ (enLW Lξ q L w R rt.k r l) :=
        fun r l => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, enLW] at hβ
      have eswR : ∀ s, z₁ (swRW Lξ q L w R rt.k s) = z₂ (swRW Lξ q L w R rt.k s) :=
        fun s => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, swRW] at hβ
      have eenR : ∀ r l, z₁ (enRW Lξ q L w R rt.k r l) = z₂ (enRW Lξ q L w R rt.k r l) :=
        fun r l => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, enRW] at hβ
      have ecM : ∀ i, z₁ (cMaskW Lξ q L w R rt.k i) = z₂ (cMaskW Lξ q L w R rt.k i) :=
        fun i => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, cMaskW] at hβ
      have ecB : z₁ (cBitW Lξ q L w R rt.k) = z₂ (cBitW Lξ q L w R rt.k) :=
        hzz _ fun ⟨c, d, β, hβ⟩ => by simp [jpW, Wires.yW, cBitW] at hβ
      simp only [ePar, CleanAux, eClean, epI, ebL, ebR, emid, eswL, eenL, eswR, eenR, ecM, ecB]
    exact supp_mono_id_mul (supp_listOp_mul (jpW Lξ q L w R rt.k).frame_hY hInd_hY hE) z k hz
  -- Toffoli count bound
  have htof_wc : ∀ s, ((wordCorr ldCorr (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
      (bankRegW Lξ q L w R rt.k) s).map Gate.tof).sum ≤ 2 * T_c := by
    intro s
    have hwa : ((wordApply (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
        (bankRegW Lξ q L w R rt.k)).map Gate.tof).sum = 0 := by
      unfold wordApply
      rw [List.map_append, List.sum_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof, add_zero]
      exact List.sum_eq_zero fun n hn => by
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hn; rfl
    simp only [wordCorr, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, hwa]
    have := hTc s
    omega
  have htof_rb : ((routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).map Gate.tof).sum ≤
      2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
    simp only [routeBoth, List.map_append, List.sum_append, List.map_map]
    have he1 : (Gate.tof ∘ Gate.map (fLW Lξ q L w R rt.k)) = Gate.tof := funext fun g => Gate.tof_map _ g
    have he2 : (Gate.tof ∘ Gate.map (fRW Lξ q L w R rt.k)) = Gate.tof := funext fun g => Gate.tof_map _ g
    rw [he1, he2]
    have := tof_route (w := w) rt
    omega
  have htof_core : (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr).tofCount ≤
      2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * R))) + 2 * T_c := by
    unfold coreFeed
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_reverse, List.sum_reverse]
    have hf := tofCount_feedWith_le (parW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k) _ (2 * T_c)
      htof_wc
    omega
  have htof_all : (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr).tofCount ≤
      (24 + 8 * c_rt) * (R * w) +
        2 * ((ldPar.map Gate.tof).sum + (ldRt.map Gate.tof).sum + T_c) := by
    unfold jpCirc
    obtain ⟨htW, -, -⟩ := (jpW Lξ q L w R rt.k).counts
      (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr)
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append, List.sum_append,
      List.map_reverse, List.sum_reverse, (jpW Lξ q L w R rt.k).tof_hY, htW]
    have hcopy : 2 * (L * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * (R * w) := by
      have h1 : 3 * (q * q) + 2 * q ≤ 3 * (q * q + (q + q)) := by omega
      have h2 : L * (3 * (q * q) + 2 * q) ≤ 3 * nEv q L := by
        unfold nEv; nlinarith
      nlinarith
    have hrt_t : 2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * R))) ≤ (12 + 8 * c_rt) * (R * w) := by
      have h1 : w * (rt.k * 2 ^ rt.k) ≤ w * (c_rt * R) := Nat.mul_le_mul_left w hk1
      have h2 : (12 + 8 * c_rt) * (R * w) = 12 * (R * w) + 8 * (w * (c_rt * R)) := by ring
      have h3 : 2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * R))) =
          12 * (R * w) + 8 * (w * (rt.k * 2 ^ rt.k)) := by ring
      omega
    have htot : (24 + 8 * c_rt) * (R * w) = 12 * (R * w) + (12 + 8 * c_rt) * (R * w) := by ring
    omega
  -- Operation count bound
  have hlen_wc : ∀ s, (wordCorr ldCorr (cMaskW Lξ q L w R rt.k) (cBitW Lξ q L w R rt.k)
      (bankRegW Lξ q L w R rt.k) s).length ≤ 2 * B_c + (R * w + R * w + 1) := by
    intro s
    rw [length_wordCorr]
    have := hBc s
    omega
  have hlen_rb : (routeBoth (Lξ := Lξ) (q := q) (L := L) (w := w) rt).length =
      2 * (w * (2 * nEv q L + 6 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
    simp only [routeBoth, List.length_append, List.length_map, length_route]
    ring
  have hop_core : (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr).opCount ≤
      4 * (w * (2 * nEv q L + 6 * (rt.k * 2 ^ rt.k) + 3 * R)) +
        3 * (R * w + R * w) + (2 * B_c + (R * w + R * w + 1)) := by
    unfold coreFeed
    simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_reverse, hlen_rb]
    have hf := opCount_feedWith_le (parW Lξ q L w R rt.k) (bankRegW Lξ q L w R rt.k) _
      (2 * B_c + (R * w + R * w + 1)) hlen_wc
    omega
  have hop_all : (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr).opCount ≤
      (59 + 24 * c_rt) * (R * w) + 2 * (ldPar.length + ldRt.length + B_c) := by
    unfold jpCirc
    obtain ⟨-, hoW, -⟩ := (jpW Lξ q L w R rt.k).counts
      (coreFeed (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldCorr)
    simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_append, List.length_reverse,
      (jpW Lξ q L w R rt.k).length_hY, hoW]
    have hcopy : 2 * (L * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * (R * w) := by
      have h1 : 3 * (q * q) + 2 * q ≤ 3 * (q * q + (q + q)) := by omega
      have h2 : L * (3 * (q * q) + 2 * q) ≤ 3 * nEv q L := by unfold nEv; nlinarith
      nlinarith
    have hrt_o : 4 * (w * (2 * nEv q L + 6 * (rt.k * 2 ^ rt.k) + 3 * R)) ≤
        (20 + 24 * c_rt) * (R * w) := by
      have h1 : w * nEv q L ≤ w * R := Nat.mul_le_mul_left w hhR
      have h2 : w * (rt.k * 2 ^ rt.k) ≤ w * (c_rt * R) := Nat.mul_le_mul_left w hk1
      have h3 : 4 * (w * (2 * nEv q L + 6 * (rt.k * 2 ^ rt.k) + 3 * R)) =
          8 * (w * nEv q L) + 24 * (w * (rt.k * 2 ^ rt.k)) + 12 * (R * w) := by ring
      have h4 : (20 + 24 * c_rt) * (R * w) = 20 * (R * w) + 24 * (w * (c_rt * R)) := by ring
      have h5 : w * R = R * w := mul_comm w R
      omega
    have hhy : L * 3 * (w + w) ≤ 6 * (R * w) := by
      have h1 : L * w ≤ R * w := Nat.mul_le_mul_right w hLR
      have h2 : L * 3 * (w + w) = 6 * (L * w) := by ring
      omega
    have hfl : 2 * (6 * (q * q)) ≤ 12 * (R * w) := by
      have : q * q ≤ R * w := le_trans (by omega : q * q ≤ R) hR_le_Rw
      omega
    have htot : (59 + 24 * c_rt) * (R * w) =
        (20 + 24 * c_rt) * (R * w) + 39 * (R * w) := by ring
    omega
  -- Legalized circuit bounds
  have htof_leg : (Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)).tofCount ≤
      (24 + 8 * c_rt) * (R * w) +
        2 * ((ldPar.map Gate.tof).sum + (ldRt.map Gate.tof).sum + T_c) :=
    le_trans (Circ.tofCount_legal_le _) htof_all
  have hop_leg : (Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)).opCount ≤
      (177 + 72 * c_rt) * (R * w) + 6 * (ldPar.length + ldRt.length + B_c) := by
    have h1 := Circ.opCount_legal_le
      (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)
    have h2 : 3 * ((59 + 24 * c_rt) * (R * w) + 2 * (ldPar.length + ldRt.length + B_c)) =
        (177 + 72 * c_rt) * (R * w) + 6 * (ldPar.length + ldRt.length + B_c) := by ring
    omega
  -- Auxiliary qubit bound
  have haux : auxQubits q L w R rt.k ≤ (16 + 3 * c_rt) * (R * w) := by
    unfold auxQubits
    have h1 : L * ((q * q + 2 * q) * (w + w)) ≤ 2 * (R * w) := by
      have : L * ((q * q + 2 * q) * (w + w)) = 2 * (nEv q L * w) := by unfold nEv; ring
      have hnw : nEv q L * w ≤ R * w := Nat.mul_le_mul_right w hhR
      omega
    have h2 : 2 ^ rt.k ≤ c_rt * (R * w) := le_trans hk2 (Nat.mul_le_mul_left c_rt hR_le_Rw)
    have h3 : rt.k * 2 ^ rt.k ≤ c_rt * (R * w) := le_trans hk1 (Nat.mul_le_mul_left c_rt hR_le_Rw)
    have hqRw : q * q + 2 * q ≤ R * w := le_trans hqR hR_le_Rw
    have htot : (16 + 3 * c_rt) * (R * w) = 16 * (R * w) + 3 * (c_rt * (R * w)) := by ring
    omega
  -- Instruction bit bound
  have hinstr : instrBits q w R rt.k ≤ (10 + 2 * c_rt) * (R * w) := by
    unfold instrBits
    have h3 : rt.k * 2 ^ rt.k ≤ c_rt * (R * w) := le_trans hk1 (Nat.mul_le_mul_left c_rt hR_le_Rw)
    have hqRw : q * q ≤ R * w := le_trans (by omega : q * q ≤ R) hR_le_Rw
    have htot : (10 + 2 * c_rt) * (R * w) = 10 * (R * w) + 2 * (c_rt * (R * w)) := by ring
    omega
  exact ⟨hhR, hrec, hout, helem, htof_leg, hop_leg, haux, hinstr⟩

/-! ### Concrete specialisations -/

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.prop53_joint_preparation_binRouter`. Specialisation of Proposition 6.3 with `BankD.binRouter` (`c_rt = 1`), giving explicit
universal constants independent of `M`, `q`, `L`, `w`, `R`. -/
theorem prop53_joint_preparation_binRouter
    (hM : 0 < M) (hq : 0 < q) (hL : 0 < L)
    (hm : IsBank m) (hb : BankD.BinsDistinct m)
    (hhb : nEv q L ≤ BankD.binsOf R)
    {ldPar ldRt : List (Gate (JPW Lξ q L w R (BankD.binRouter R (nEv q L) hhb).k))}
    {ldCorr : Bits (Fin (R * w + R * w)) →
      List (Gate (JPW Lξ q L w R (BankD.binRouter R (nEv q L) hhb).k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := BankD.binRouter R (nEv q L) hhb)
      posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m (BankD.binRouter R (nEv q L) hhb) ldRt)
    (hCorr : ValidCorrLoader hw outerOf G m (BankD.binRouter R (nEv q L) hhb) ldCorr)
    {B_c T_c : ℕ}
    (hBc : ∀ s, (ldCorr s).length ≤ B_c)
    (hTc : ∀ s, ((ldCorr s).map Gate.tof).sum ≤ T_c)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (JPW Lξ q L w R (BankD.binRouter R (nEv q L) hhb).k)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      z ∘ parW Lξ q L w R (BankD.binRouter R (nEv q L) hhb).k = bzero ∧
      CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) (BankD.binRouter R (nEv q L) hhb) z) :
    let rt := BankD.binRouter R (nEv q L) hhb
    let c := Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldCorr)
    nEv q L ≤ R ∧
    RecordsAre c
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k) (jpQ hw outerOf G m) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₀)
      (outPhaseStates outerOf grpOf posOf G rt * E₀)
      1 (teleWeights (R * w)) ∧
    c.Elem ∧
    c.tofCount ≤ 32 * (R * w) + 2 * ((ldPar.map Gate.tof).sum + (ldRt.map Gate.tof).sum + T_c) ∧
    c.opCount ≤ 249 * (R * w) + 6 * (ldPar.length + ldRt.length + B_c) ∧
    auxQubits q L w R rt.k ≤ 19 * (R * w) ∧
    instrBits q w R rt.k ≤ 12 * (R * w) := by
  have hhR : nEv q L ≤ R := h_le_R_of_isBank hm hM
  have h1R : 1 ≤ R := by
    have : 1 ≤ nEv q L := by unfold nEv; nlinarith
    omega
  have hk1 : (BankD.binRouter R (nEv q L) hhb).k * 2 ^ (BankD.binRouter R (nEv q L) hhb).k ≤ 1 * R := by
    simpa [one_mul] using BankD.binRouter_cost R (nEv q L) hhb
  have hk2 : 2 ^ (BankD.binRouter R (nEv q L) hhb).k ≤ 1 * R := by
    rw [one_mul]
    rcases Nat.eq_zero_or_pos (BankD.binRouter R (nEv q L) hhb).k with hk0 | hkpos
    · rw [hk0, pow_zero]; exact h1R
    · exact le_trans (Nat.le_mul_of_pos_left _ hkpos) (BankD.binRouter_cost R (nEv q L) hhb)
  have hres := prop53_joint_preparation hw outerOf grpOf posOf G m (BankD.binRouter R (nEv q L) hhb)
    hM hq hL hm (BankD.tests_binRouter hhb hm hb) hk1 hk2 hPar hRt hCorr hBc hTc hE
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1,
    hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- Explicit `X`-gate loader for a fixed packed matrix `F̂` (`Lx = 0`, Eq. (176)):
loads the `2 R w + 1` classical correction bits of outcome `s` in `≤ 2 R w + 1` elementary
`X` gates and `0` Toffoli gates. -/
noncomputable def fixedCorrLoader
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q L) → Fin R × Fin R) (rt : Router R (nEv q L))
    (s : Bits (Fin (R * w + R * w))) : List (Gate (JPW Lξ q L w R rt.k)) :=
  let Q₀ : Matrix (Fin (R * w + R * w)) (Fin (R * w + R * w)) (ZMod 2) :=
    blockQ (jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0)
  let mask := matVecBits (Q₀ + Q₀ᵀ) s
  let bit := decide (zquad Q₀ s = 1)
  ((List.finRange (R * w + R * w)).filter fun i => mask i).map
      (fun i => Gate.x (cMaskW Lξ q L w R rt.k i)) ++
    if bit then [Gate.x (cBitW Lξ q L w R rt.k)] else []

lemma validCorrLoader_fixed
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2)) :
    ValidCorrLoader (Lξ := Lξ) (Lx := 0) hw (fun _ => Fin.elim0) (fun _ => G₀) m rt
      (fixedCorrLoader (Lξ := Lξ) hw G₀ m rt) := by
  set Q₀ := blockQ (jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0) with hQ₀
  refine ⟨fun s g hg => ?_, fun s g hg => ?_, fun s g hg v hv => ?_, fun s z hM hB => ?_⟩
  · simp only [fixedCorrLoader, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · trivial
    · split_ifs at h2 <;> simp at h2; subst h2; trivial
  · simp only [fixedCorrLoader, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · trivial
    · split_ifs at h2 <;> simp at h2; subst h2; trivial
  · simp only [fixedCorrLoader, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨i, -, rfl⟩ | h2
    · simp only [Gate.targets, List.mem_singleton] at hv; exact Or.inl ⟨i, hv.symm⟩
    · split_ifs at h2
      · simp only [List.mem_singleton] at h2; subst h2
        simp only [Gate.targets, List.mem_singleton] at hv; exact Or.inr hv.symm
      · simp at h2
  · have hstep : ∀ (l : List (Fin (R * w + R * w))), l.Nodup →
        ∀ (y : Bits (JPW Lξ q L w R rt.k)) (v : JPW Lξ q L w R rt.k),
        listFn (l.map fun i => Gate.x (cMaskW Lξ q L w R rt.k i)) y v =
          if ∃ i ∈ l, cMaskW Lξ q L w R rt.k i = v then !y v else y v := by
      intro l
      induction l with
      | nil => intro _ y v; simp
      | cons i l ih =>
        intro hnd y v
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, listFn_cons, Function.comp_apply, ih hnd.2]
        have hxi : (Gate.x (cMaskW Lξ q L w R rt.k i)).fn y =
            Function.update y (cMaskW Lξ q L w R rt.k i) (!y (cMaskW Lξ q L w R rt.k i)) := rfl
        rw [hxi]
        by_cases hv : cMaskW Lξ q L w R rt.k i = v
        · subst hv
          have hnot : ¬∃ j ∈ l, cMaskW Lξ q L w R rt.k j = cMaskW Lξ q L w R rt.k i := by
            rintro ⟨j, hj, hji⟩
            have : j = i := by simpa [cMaskW] using hji
            exact hnd.1 (this ▸ hj)
          rw [if_neg hnot, Function.update_self, if_pos ⟨i, List.mem_cons_self, rfl⟩]
        · rw [Function.update_of_ne (Ne.symm hv)]
          congr 1
          apply propext
          constructor
          · rintro ⟨j, hj, hjv⟩; exact ⟨j, List.mem_cons_of_mem _ hj, hjv⟩
          · rintro ⟨j, hj, hjv⟩
            rcases List.mem_cons.1 hj with rfl | hj'
            · exact absurd hjv hv
            · exact ⟨j, hj', hjv⟩
    have hnd : ((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).Nodup :=
      (List.nodup_finRange _).filter _
    set z₁ := listFn (((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).map
        fun i => Gate.x (cMaskW Lξ q L w R rt.k i)) z with hz₁
    have hz₁_m : ∀ i, z₁ (cMaskW Lξ q L w R rt.k i) = matVecBits (Q₀ + Q₀ᵀ) s i := by
      intro i
      rw [hz₁, hstep _ hnd z]
      by_cases hm : matVecBits (Q₀ + Q₀ᵀ) s i = true
      · rw [if_pos ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, hm⟩, rfl⟩, hM i, hm]; rfl
      · have hnot : ¬∃ j ∈ (List.finRange (R * w + R * w)).filter (fun i => matVecBits (Q₀ + Q₀ᵀ) s i),
            cMaskW Lξ q L w R rt.k j = cMaskW Lξ q L w R rt.k i := by
          rintro ⟨j, hj, hji⟩
          have : j = i := by simpa [cMaskW] using hji
          subst this
          exact hm (List.mem_filter.1 hj).2
        rw [if_neg hnot, hM i]
        exact (Bool.eq_false_iff.2 hm).symm
    have hz₁_b : z₁ (cBitW Lξ q L w R rt.k) = false := by
      rw [hz₁, hstep _ hnd z, if_neg (by rintro ⟨_, _, h⟩; simp [cMaskW, cBitW] at h), hB]
    have hjpQ : ∀ ξ, jpQ hw (fun _ : Bits (Fin Lξ) => Fin.elim0) (fun _ => G₀) m ξ = Q₀ :=
      fun _ => rfl
    have hfc : fixedCorrLoader (Lξ := Lξ) hw G₀ m rt s =
        (((List.finRange (R * w + R * w)).filter fun i => matVecBits (Q₀ + Q₀ᵀ) s i).map
          fun i => Gate.x (cMaskW Lξ q L w R rt.k i)) ++
        if decide (zquad Q₀ s = 1) then [Gate.x (cBitW Lξ q L w R rt.k)] else [] := rfl
    constructor
    · funext i
      rw [hfc, listFn_append]
      dsimp only [Function.comp_apply]
      rw [← hz₁, corrMask, hjpQ]
      split_ifs with hb
      · simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
          Function.update_of_ne (show cMaskW Lξ q L w R rt.k i ≠ cBitW Lξ q L w R rt.k by
            simp [cMaskW, cBitW])]
        exact hz₁_m i
      · simp only [listFn_nil, id]
        exact hz₁_m i
    · rw [hfc, listFn_append]
      dsimp only [Function.comp_apply]
      rw [← hz₁, corrBit, hjpQ]
      split_ifs with hb
      · simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, xFun,
          Function.update_self, hz₁_b, hb]; rfl
      · simp only [listFn_nil, id, hz₁_b]
        exact (Bool.eq_false_iff.2 hb).symm

/-- This result holds under the hypotheses of `Graded.Supply.JointPrep.prop53_joint_preparation_fixed`. **Proposition 6.3 for a single fixed matrix `F̂`** (`Lx = 0`, Eq. (176)):
the correction loader is built in (`≤ 2 R w + 1` elementary `X` gates, `0` Toffoli gates), so
apart from reading and erasing `O(R)` parity and routing instruction bits (`ldPar`, `ldRt`),
preparation of the `3 L` phase states uses `O(R w)` elementary operations and auxiliary qubits. -/
theorem prop53_joint_preparation_fixed
    (G₀ : Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
    (hM : 0 < M) (hq : 0 < q) (hL : 0 < L) {c_rt : ℕ}
    (hm : IsBank m) (hrt : BatchW.Tests m rt)
    (hk1 : rt.k * 2 ^ rt.k ≤ c_rt * R) (hk2 : 2 ^ rt.k ≤ c_rt * R)
    {ldPar ldRt : List (Gate (JPW Lξ q L w R rt.k))}
    (hPar : ValidParLoader (L := L) (w := w) (R := R) (rt := rt) posOf ldPar)
    (hRt : ValidRtLoader (q := q) (L := L) (w := w) grpOf m rt ldRt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (JPW Lξ q L w R rt.k)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      z ∘ parW Lξ q L w R rt.k = bzero ∧ CleanAux (Lξ := Lξ) (q := q) (L := L) (w := w) rt z) :
    let ldC := fixedCorrLoader (Lξ := Lξ) hw G₀ m rt
    let c := Circ.legal (jpCirc (Lξ := Lξ) (q := q) (L := L) (w := w) rt ldPar ldRt ldC)
    nEv q L ≤ R ∧
    RecordsAre c
      (selQ (labW Lξ q L w R rt.k) (parW Lξ q L w R rt.k)
          (fun _ => blockQ (jpFhat hw (fun (_ : Bits (Fin 0)) => G₀) m Fin.elim0)) *
        listOp (hReg (parW Lξ q L w R rt.k)) * E₀)
      (outPhaseStates (fun _ => Fin.elim0) grpOf posOf (fun _ => G₀) rt * E₀)
      1 (teleWeights (R * w)) ∧
    c.Elem ∧
    c.tofCount ≤ (24 + 8 * c_rt) * (R * w) +
      2 * ((ldPar.map Gate.tof).sum + (ldRt.map Gate.tof).sum) ∧
    c.opCount ≤ (195 + 72 * c_rt) * (R * w) + 6 * (ldPar.length + ldRt.length) ∧
    auxQubits q L w R rt.k ≤ (16 + 3 * c_rt) * (R * w) ∧
    instrBits q w R rt.k ≤ (10 + 2 * c_rt) * (R * w) := by
  have h1R : 1 ≤ R := by
    have hhR : nEv q L ≤ R := h_le_R_of_isBank hm hM
    have : 1 ≤ nEv q L := by unfold nEv; nlinarith
    omega
  have h1_le_Rw : 1 ≤ R * w := le_trans h1R (Nat.le_mul_of_pos_right R hw)
  have hBc : ∀ s, (fixedCorrLoader (Lξ := Lξ) hw G₀ m rt s).length ≤ R * w + R * w + 1 := by
    intro s
    unfold fixedCorrLoader
    rw [List.length_append, List.length_map]
    have h1 := List.length_filter_le
      (fun i => matVecBits (blockQ (jpFhat hw (fun _ : Bits (Fin 0) => G₀) m Fin.elim0) +
        (blockQ (jpFhat hw (fun _ : Bits (Fin 0) => G₀) m Fin.elim0))ᵀ) s i)
      (List.finRange (R * w + R * w))
    rw [List.length_finRange] at h1
    split_ifs <;> simp <;> omega
  have hTc : ∀ s, ((fixedCorrLoader (Lξ := Lξ) hw G₀ m rt s).map Gate.tof).sum ≤ 0 := by
    intro s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
    simp only [fixedCorrLoader, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩ | h2
    · rfl
    · split_ifs at h2 <;> simp at h2; subst h2; rfl
  have hres := prop53_joint_preparation hw (fun _ : Bits (Fin Lξ) => Fin.elim0) grpOf posOf
    (fun _ => G₀) m rt hM hq hL hm hrt hk1 hk2 hPar hRt
    (validCorrLoader_fixed hw m rt G₀) hBc hTc hE
  refine ⟨hres.1, hres.2.1, hres.2.2.2.1, ?_, ?_, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩
  · have := hres.2.2.2.2.1; omega
  · have h1 := hres.2.2.2.2.2.1
    have h2 : (195 + 72 * c_rt) * (R * w) = (177 + 72 * c_rt) * (R * w) + 18 * (R * w) := by ring
    omega

end Core

/-! ### Records of a measured circuit that acts on a set of wires

A copying or erasing circuit may contain measurements. The lemmas below use only its record maps
(`Circ.recs`), so they apply to every circuit of the model. -/

section MeasuredRecords

open Level.USup (CircOn)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Prop}

/-- A circuit whose wires lie in `U` is the relabeling of a circuit on the wires `U`. -/
lemma exists_map_of_circOn : ∀ {c : Circ ι}, CircOn U c →
    ∃ c₀ : Circ {v // U v}, c₀.map Subtype.val = c
  | .stop, _ => ⟨.stop, rfl⟩
  | .gate g _, ⟨hg, h⟩ => by
    obtain ⟨c₀, rfl⟩ := exists_map_of_circOn h
    exact ⟨.gate (pullGate U g hg) c₀, by rw [Circ.map, map_pullGate]⟩
  | .meas i _ _, ⟨hi, h, h'⟩ => by
    obtain ⟨c₀, rfl⟩ := exists_map_of_circOn h
    obtain ⟨d₀, rfl⟩ := exists_map_of_circOn h'
    exact ⟨.meas ⟨i, hi⟩ c₀ d₀, rfl⟩

/-- Every record map of a circuit on the wires `U` is the lift of an operator on these wires. -/
lemma recs_eq_liftOp [DecidablePred U] {c : Circ ι} (hc : CircOn U c) {K : Op ι} (hK : K ∈ c.recs) :
    ∃ K₀, K = liftOp (Subtype.val : {v // U v} → ι) K₀ := by
  obtain ⟨c₀, rfl⟩ := exists_map_of_circOn hc
  rw [Circ.recs_map Subtype.val_injective, List.mem_map] at hK
  obtain ⟨K₀, -, rfl⟩ := hK
  exact ⟨K₀, rfl⟩

/-- A record map of a circuit on the wires `U` changes no other wire. -/
lemma recs_apply_off {c : Circ ι} (hc : CircOn U c) {K : Op ι} (hK : K ∈ c.recs)
    {z z' : Bits ι} (h : K z' z ≠ 0) : ∀ v, ¬U v → z' v = z v := by
  classical
  obtain ⟨K₀, rfl⟩ := recs_eq_liftOp hc hK
  rw [liftOp_apply Subtype.val_injective] at h
  exact of_agreeOff_val (not_not.1 fun hn => h (if_neg hn))

/-- A record map of a circuit on the wires `U` commutes with gates on other wires. -/
lemma recs_comm_listOp {c : Circ ι} (hc : CircOn U c) {K : Op ι} (hK : K ∈ c.recs)
    {gs : List (Gate ι)} {V : ι → Prop} (hg : Frame gs V) (hUV : ∀ v, U v → ¬V v) :
    K * listOp gs = listOp gs * K := by
  classical
  obtain ⟨K₀, rfl⟩ := recs_eq_liftOp hc hK
  rw [listOp_eq_liftOp_of_frame V gs hg]
  exact liftOp_comm Subtype.val_injective Subtype.val_injective
    (fun a b hab => hUV a.1 a.2 (by rw [hab]; exact b.2)) _ _

/-- The rows of `K * Y` satisfy `P'` if `K` maps every basis state in the rows of `Y` to
basis states with `P'`. -/
lemma supp_op_mul {K : Op ι} {κ : Type*} {Y : Matrix (Bits ι) κ ℂ} {P P' : Bits ι → Prop}
    (hY : ∀ z k, Y z k ≠ 0 → P z) (hK : ∀ z, P z → ∀ z', K z' z ≠ 0 → P' z') :
    ∀ z k, (K * Y) z k ≠ 0 → P' z := by
  intro z k hz
  rw [Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact hK y (hY y k (right_ne_zero_of_mul hy)) z (left_ne_zero_of_mul hy)

/-- **A diagonal phase after an operator.** If the phase `θ` has the constant value `θ' z` on the
basis states that `K` produces from `|z⟩`, then `D_θ K = K D_θ'` on these inputs. The operator
`K` may produce a superposition. -/
lemma mono_id_mul_op_mul {K : Op ι} {κ : Type*} {Y : Matrix (Bits ι) κ ℂ} {P : Bits ι → Prop}
    (hY : ∀ z k, Y z k ≠ 0 → P z) {θ θ' : Bits ι → ℂ}
    (hθ : ∀ z, P z → ∀ z', K z' z ≠ 0 → θ z' = θ' z) :
    mono id θ * (K * Y) = K * (mono id θ' * Y) := by
  ext z' k
  rw [mono_id_eq_diagonal, mono_id_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_apply,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.diagonal_mul]
  by_cases h1 : K z' z = 0
  · simp [h1]
  by_cases h2 : Y z k = 0
  · simp [h2]
  rw [hθ z (hY z k h2) z' h1]
  ring

/-- An operator with the columns `g |z⟩` on the rows of `Y` multiplies `Y` by `g`. -/
lemma op_mul_eq_smul {A : Op ι} {κ : Type*} {Y : Matrix (Bits ι) κ ℂ} {P : Bits ι → Prop}
    (hY : ∀ z k, Y z k ≠ 0 → P z) {g : ℂ}
    (hA : ∀ z, P z → ∀ z', A z' z = if z' = z then g else 0) : A * Y = g • Y := by
  ext z' k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_eq_single z']
  · by_cases h : Y z' k = 0
    · simp [h]
    · rw [hA z' (hY z' k h), if_pos rfl]
  · intro z _ hz
    by_cases h : Y z k = 0
    · simp [h]
    · rw [hA z (hY z k h), if_neg hz.symm, zero_mul]
  · simp

/-- **Sequential composition, one record at a time.** The amplitudes of the second circuit may
depend on the record of the first. -/
lemma recordsAre_seq_of_records {K K' : Type*} [Fintype K'] {c d : Circ ι}
    {E : Matrix (Bits ι) K ℂ} {E' : Matrix (Bits ι) K' ℂ} {V : Matrix K' K ℂ}
    {α : Type*} {as : List α} {f : α → List ℝ}
    (h : List.Forall₂ (fun (T : Op ι) a => RecordsAre d (T * E) E' V (f a)) c.recs as) :
    RecordsAre (c.seq d) E E' V (as.flatMap f) := by
  unfold RecordsAre at h ⊢
  rw [Circ.recs_seq]
  refine List.rel_flatMap h fun T a hTa => ?_
  rw [List.forall₂_map_left_iff]
  exact hTa.imp fun S g hS => by rw [Matrix.mul_assoc, hS]

/-- If every record of a circuit returns the basis state `|z⟩` with a real amplitude, the squares
of the amplitudes sum to one. -/
lemma sum_sq_of_records {c : Circ ι} {z : Bits ι} {γ : List ℝ}
    (h : List.Forall₂ (fun (T : Op ι) (g : ℝ) => ∀ z', T z' z = if z' = z then (g : ℂ) else 0)
      c.recs γ) : (γ.map (· ^ 2)).sum = 1 := by
  have h1 : ∀ {l : List (Op ι)} {δ : List ℝ}, List.Forall₂ (fun (T : Op ι) (g : ℝ) =>
      ∀ z', T z' z = if z' = z then (g : ℂ) else 0) l δ →
      ((l.map fun T => Tᴴ * T).sum z z : ℂ) = (((δ.map (· ^ 2)).sum : ℝ) : ℂ) := by
    intro l δ hl
    induction hl with
    | nil => simp
    | @cons T g _ _ hT _ ih =>
      rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons,
        Matrix.mul_apply, Finset.sum_eq_single z (fun z' _ hz' => by rw [hT z', if_neg hz',
          mul_zero]) (by simp), Matrix.conjTranspose_apply, hT z, if_pos rfl]
      push_cast
      rw [Complex.star_def, Complex.conj_ofReal, sq]
  have h2 := h1 h
  rw [Circ.sum_recs, Matrix.one_apply_eq] at h2
  exact_mod_cast h2.symm

/-- If `gs` acts as the basis map `φ` and `hs` is a left inverse of `gs`, for example the inverse
circuit, then `hs` maps `|φ z⟩` back to `|z⟩`. -/
lemma erase_acts_of_mul_eq_one {gs hs : List (Gate ι)} {P : Bits ι → Prop}
    {φ : Bits ι → Bits ι} (h : ActsAs gs P φ) (hinv : listOp hs * listOp gs = 1) :
    ∀ z, P z → ∀ z', listOp hs z' (φ z) = if z' = z then 1 else 0 := by
  intro z hz z'
  rw [← h.mul_apply_right (listOp hs) hz z', hinv, Matrix.one_apply]

end MeasuredRecords

/-! ### Abstract coherent copy/erase interface (Proposition 6.3 without `Bank.Router`) -/

section AbstractCopyErase

/-- Wire layout for Proposition 6.3 accepting an arbitrary coherent copy/erase implementation
with scratch wires `CopyWork` and optional copy-instruction bits `CopyInstr`. -/
abbrev JPWAbs (Lξ q L w R : ℕ) (CopyWork CopyInstr : Type) : Type :=
  Reg Lξ q L w ⊕ Fin (R * w + R * w) ⊕ (Fin R × Fin w) ⊕ (Fin R × Fin w) ⊕
    (Fin (R * w + R * w) ⊕ Unit) ⊕ CopyWork ⊕ CopyInstr

section LayoutAbs

variable (Lξ q L w R : ℕ) (CopyWork CopyInstr : Type)

def jpWAbs : Wires (JPWAbs Lξ q L w R CopyWork CopyInstr) Lξ q L w := ⟨Sum.inl, Sum.inl_injective⟩
def labAbs (i : Fin Lξ) : JPWAbs Lξ q L w R CopyWork CopyInstr := (jpWAbs Lξ q L w R CopyWork CopyInstr).lab i
def parAbs (i : Fin (R * w + R * w)) : JPWAbs Lξ q L w R CopyWork CopyInstr := .inr (.inl i)
def dstAbs (c : Fin L) (d : Fin 3) (β : Fin (w + w)) : JPWAbs Lξ q L w R CopyWork CopyInstr :=
  (jpWAbs Lξ q L w R CopyWork CopyInstr).yW c d β
def bLAbs (r : Fin R) (b : Fin w) : JPWAbs Lξ q L w R CopyWork CopyInstr := .inr (.inr (.inl (r, b)))
def bRAbs (r : Fin R) (b : Fin w) : JPWAbs Lξ q L w R CopyWork CopyInstr := .inr (.inr (.inr (.inl (r, b))))
def bankRegAbs : Fin (R * w + R * w) → JPWAbs Lξ q L w R CopyWork CopyInstr :=
  Fin.append (fun p => bLAbs Lξ q L w R CopyWork CopyInstr (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun p => bRAbs Lξ q L w R CopyWork CopyInstr (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
def cMaskAbs (i : Fin (R * w + R * w)) : JPWAbs Lξ q L w R CopyWork CopyInstr :=
  .inr (.inr (.inr (.inr (.inl (.inl i)))))
def cBitAbs : JPWAbs Lξ q L w R CopyWork CopyInstr :=
  .inr (.inr (.inr (.inr (.inl (.inr ())))))
def workAbs (a : CopyWork) : JPWAbs Lξ q L w R CopyWork CopyInstr :=
  .inr (.inr (.inr (.inr (.inr (.inl a)))))
def instrAbs (a : CopyInstr) : JPWAbs Lξ q L w R CopyWork CopyInstr :=
  .inr (.inr (.inr (.inr (.inr (.inr a)))))

def auxQubitsAbs [Fintype CopyWork] [Fintype CopyInstr] : ℕ :=
  (q * q + 2 * q + 2 * (q * q) + L * ((q * q + 2 * q) * (w + w))) +
    (2 * (R * w) + (R * w + R * w + 1) + Fintype.card CopyWork + Fintype.card CopyInstr)

def instrBitsAbs [Fintype CopyInstr] : ℕ :=
  q * q + (R * w + R * w + 1) + Fintype.card CopyInstr

theorem card_JPWAbs [Fintype CopyWork] [Fintype CopyInstr] :
    Fintype.card (JPWAbs Lξ q L w R CopyWork CopyInstr) =
      Lξ + (R * w + R * w) + L * (3 * (w + w)) + auxQubitsAbs q L w R CopyWork CopyInstr := by
  have hreg := Wires.card_reg (L := Lξ) (q := q) (H := L) (w := w)
  simp only [JPWAbs, auxQubitsAbs, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, hreg]
  ring

end LayoutAbs

section AbsCore

variable {Lξ Lx M q L w R : ℕ}
variable {CopyWork CopyInstr : Type}
variable [Fintype CopyWork] [DecidableEq CopyWork] [Fintype CopyInstr] [DecidableEq CopyInstr]
variable (hw : 0 < w)
variable (outerOf : Bits (Fin Lξ) → Bits (Fin Lx))
variable (grpOf : Bits (Fin Lξ) → Fin M)
variable (posOf : Bits (Fin Lξ) → Fin q × Fin q)
variable (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin L → Matrix (Fin w) (Fin w) (ZMod 2))
variable (m : Fin M → Fin (nEv q L) → Fin R × Fin R)

lemma feedWires_abs :
    FeedWires (parAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr)
      (labAbs Lξ q L w R CopyWork CopyInstr) where
  hr _ _ h := by simpa [parAbs] using h
  hro i j := by
    by_cases hj : (j : ℕ) < R * w
    · simp [bankRegAbs, Fin.append, Fin.addCases, hj, parAbs, bLAbs]
    · simp [bankRegAbs, Fin.append, Fin.addCases, hj, parAbs, bRAbs]
  hlr i j := by simp [labAbs, jpWAbs, Wires.lab, parAbs]

/-- Clean auxiliary state on `JPWAbs`: all parity, bank, correction, copy-scratch, and
copy-instruction wires are zero. -/
def CleanAuxAbs (z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) : Prop :=
  (jpWAbs Lξ q L w R CopyWork CopyInstr).Clean z ∧
  (∀ p, z ((jpWAbs Lξ q L w R CopyWork CopyInstr).pI p) = false) ∧
  (∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
  (∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
  (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) ∧
  z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false ∧
  (∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) = false) ∧
  (∀ a, z (instrAbs Lξ q L w R CopyWork CopyInstr a) = false)

/-- Specification of an arbitrary classical elementary parity-indicator loader on `JPWAbs`. -/
structure ValidParLoaderAbs (ldPar : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))) : Prop where
  elem : ∀ g ∈ ldPar, g.Elem
  classical : ∀ g ∈ ldPar, Classical g
  frame : Frame ldPar (fun v => (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
    (∃ p, (jpWAbs Lξ q L w R CopyWork CopyInstr).pI p = v))
  targets : ∀ g ∈ ldPar, ∀ v ∈ g.targets, ∃ p, (jpWAbs Lξ q L w R CopyWork CopyInstr).pI p = v
  loads : ∀ z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr),
    (∀ p, z ((jpWAbs Lξ q L w R CopyWork CopyInstr).pI p) = false) →
    ∀ p, listFn ldPar z ((jpWAbs Lξ q L w R CopyWork CopyInstr).pI p) =
      decide (p = posOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))

/-- Specification of an arbitrary classical elementary correction-word loader on `JPWAbs`. -/
structure ValidCorrLoaderAbs
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))) : Prop where
  elem : ∀ s, ∀ g ∈ ldCorr s, g.Elem
  classical : ∀ s, ∀ g ∈ ldCorr s, Classical g
  targets : ∀ s, ∀ g ∈ ldCorr s, ∀ v ∈ g.targets,
    (∃ i, cMaskAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
      cBitAbs Lξ q L w R CopyWork CopyInstr = v
  loads : ∀ s (z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)),
    (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) →
    z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false →
    (fun i => listFn (ldCorr s) z (cMaskAbs Lξ q L w R CopyWork CopyInstr i)) =
      corrMask (jpQ hw outerOf G m) s (z ∘ labAbs Lξ q L w R CopyWork CopyInstr) ∧
    listFn (ldCorr s) z (cBitAbs Lξ q L w R CopyWork CopyInstr) =
      corrBit (jpQ hw outerOf G m) s (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)

/-- The wires that a copying circuit may use: the preserved label, the two banks, the stored
registers, the copy scratch and the copy-instruction bits. -/
def CopyWire (Lξ q L w R : ℕ) (CopyWork CopyInstr : Type)
    (v : JPWAbs Lξ q L w R CopyWork CopyInstr) : Prop :=
  (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
  (∃ r b, bLAbs Lξ q L w R CopyWork CopyInstr r b = v) ∨
  (∃ r b, bRAbs Lξ q L w R CopyWork CopyInstr r b = v) ∨
  (∃ e b, (jpWAbs Lξ q L w R CopyWork CopyInstr).sW (evE q L e).1 (evE q L e).2 b = v) ∨
  (∃ a, workAbs Lξ q L w R CopyWork CopyInstr a = v) ∨
  (∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)

/-- The basis states on which copying is specified: both banks and the copy scratch are zero, and
the copy-instruction bits are ready for the group of the label. -/
def CopyClean {Lξ M q L w R : ℕ} {CopyWork CopyInstr : Type}
    (grpOf : Bits (Fin Lξ) → Fin M) (copyReady : Fin M → Bits CopyInstr → Prop)
    (z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) : Prop :=
  (∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
  (∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
  (∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) = false) ∧
  copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
    (z ∘ instrAbs Lξ q L w R CopyWork CopyInstr)

/-- The basis state `z'` is a correct copy of `z`: it has the same label, and its left and right
banks hold the left and right halves of the `h = (q^2 + 2 q) L` stored registers of `z` at the
endpoints of the matching `m (grpOf ξ)` and zero elsewhere. Nothing is asked of the stored
registers, the scratch and the instruction bits of `z'`. -/
def Copied {Lξ M q L w R : ℕ} {CopyWork CopyInstr : Type}
    (grpOf : Bits (Fin Lξ) → Fin M) (m : Fin M → Fin (nEv q L) → Fin R × Fin R)
    (z z' : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) : Prop :=
  z' ∘ labAbs Lξ q L w R CopyWork CopyInstr = z ∘ labAbs Lξ q L w R CopyWork CopyInstr ∧
  (∀ r b, bv (z' (bLAbs Lξ q L w R CopyWork CopyInstr r b)) =
    ∑ e : Fin (nEv q L), if (m (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)) e).1 = r
      then bv (z ((jpWAbs Lξ q L w R CopyWork CopyInstr).sW (evE q L e).1 (evE q L e).2
        (Fin.castAdd w b)))
      else 0) ∧
  (∀ r b, bv (z' (bRAbs Lξ q L w R CopyWork CopyInstr r b)) =
    ∑ e : Fin (nEv q L), if (m (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)) e).2 = r
      then bv (z ((jpWAbs Lξ q L w R CopyWork CopyInstr).sW (evE q L e).1 (evE q L e).2
        (Fin.natAdd w b)))
      else 0)

/-- **Coherent copying and erasing for Proposition 6.3** (no `Bank.Router` required). Apart from
the absence of `T` and `T†` gates and the wires of `copyC`, the contract constrains the two
circuits only through their action on the clean basis states `CopyClean`.

* `copyC` and `eraseC` are two circuits without `T` gates. They may contain Hadamard and phase
  gates and measurements, and later gates may depend on the outcomes. `copyC` uses only the wires
  `CopyWire`, which include the label.
* `copy_spec`: every record of `copyC` maps a clean basis state to a combination of basis states
  that are correct copies of it (`Copied`). The scratch may hold any intermediate results, also in
  superposition.
* `erase_spec`: for every record of `copyC` and every record of `eraseC` after it, erasing the
  copy returns the clean basis state, multiplied by an amplitude that does not depend on it. The
  list `amps` has one entry for each record of `copyC`, the list of the amplitudes of the records
  of `eraseC`. A diagonal phase between the two circuits then acts on the copied values.
* `ldCopy` is a classical loader of the copy-instruction bits. It may be empty, since `copyC` can
  read the label itself.

If neither circuit contains a measurement and erasing undoes copying exactly, then
`amps = [[1]]`. `CopyEraseSpec.ofActs` and `CopyEraseSpec.ofClassical` construct such contracts
from the action on basis states and from classical gates. -/
structure CopyEraseSpec
    {Lξ M q L w R : ℕ} {CopyWork CopyInstr : Type}
    [Fintype CopyWork] [DecidableEq CopyWork] [Fintype CopyInstr] [DecidableEq CopyInstr]
    (grpOf : Bits (Fin Lξ) → Fin M) (m : Fin M → Fin (nEv q L) → Fin R × Fin R) where
  copyC : Circ (JPWAbs Lξ q L w R CopyWork CopyInstr)
  eraseC : Circ (JPWAbs Lξ q L w R CopyWork CopyInstr)
  ldCopy : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))
  copyReady : Fin M → Bits CopyInstr → Prop
  amps : List (List ℝ)
  copy_noT : copyC.NoT
  erase_noT : eraseC.NoT
  copy_frame : Level.USup.CircOn (CopyWire Lξ q L w R CopyWork CopyInstr) copyC
  copy_spec : ∀ K ∈ copyC.recs, ∀ z, CopyClean grpOf copyReady z → ∀ z', K z' z ≠ 0 →
    Copied grpOf m z z'
  erase_spec : List.Forall₂ (fun K a => List.Forall₂ (fun (T : Op _) (g : ℝ) =>
    ∀ z, CopyClean grpOf copyReady z → ∀ z', (T * K) z' z = if z' = z then (g : ℂ) else 0)
      eraseC.recs a) copyC.recs amps
  ld_elem : ∀ g ∈ ldCopy, g.Elem
  ld_classical : ∀ g ∈ ldCopy, Classical g
  ld_frame : Frame ldCopy (fun v => (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
    (∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v))
  ld_targets : ∀ g ∈ ldCopy, ∀ v ∈ g.targets, ∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v
  ld_loads : ∀ z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr),
    (∀ a, z (instrAbs Lξ q L w R CopyWork CopyInstr a) = false) →
    copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
      (listFn ldCopy z ∘ instrAbs Lξ q L w R CopyWork CopyInstr)

namespace CopyEraseSpec

variable {grpOf : Bits (Fin Lξ) → Fin M} {m : Fin M → Fin (nEv q L) → Fin R × Fin R}

/-- The record amplitudes of copying, the consumption of a phase state of `2 n` qubits, and
erasing: the amplitude `2^{-n}` of each record of the consumption times an amplitude in `amps`. -/
noncomputable def weights
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    (n : ℕ) : List ℝ :=
  spec.amps.flatMap fun a => (teleWeights n).flatMap fun t => a.map (· * t)

/-- If copying and erasing have amplitude one, as for measurement-free circuits that undo each
other exactly, the record amplitudes are those of the consumption, `2^{-n}` for each record. -/
lemma weights_eq_teleWeights
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    (h : spec.amps = [[1]]) (n : ℕ) : spec.weights n = teleWeights n := by
  simp [weights, h]

/-- Every record amplitude is `2^{-n}` times an amplitude of copying and erasing. -/
lemma mem_weights
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    {n : ℕ} {γ : ℝ} (h : γ ∈ spec.weights n) :
    ∃ g ∈ spec.amps.flatten, γ = g * (1 / 2 : ℝ) ^ n := by
  simp only [weights, List.mem_flatMap, List.mem_map] at h
  obtain ⟨a, ha, t, ht, g, hg, rfl⟩ := h
  exact ⟨g, List.mem_flatten.2 ⟨a, ha, hg⟩, by rw [mem_teleWeights ht]⟩

/-- **The record probabilities of the contract sum to one.** The amplitudes are data of the
contract, but every contract has a clean basis state, so the squares of the amplitudes of copying
followed by erasing sum to one, and so do the squares of `weights n`. -/
theorem sum_sq_weights
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    (n : ℕ) : ((spec.weights n).map (· ^ 2)).sum = 1 := by
  have hoff : ∀ v, (∀ a, instrAbs Lξ q L w R CopyWork CopyInstr a ≠ v) →
      listFn spec.ldCopy (fun _ => false) v = false := fun v hv =>
    listFn_apply_of_not_target _ v fun g hg ht =>
      let ⟨a, ha⟩ := spec.ld_targets g hg v ht
      hv a ha
  have hz : CopyClean grpOf spec.copyReady (listFn spec.ldCopy fun _ => false) := by
    refine ⟨fun r b => hoff _ fun a => by simp [instrAbs, bLAbs],
      fun r b => hoff _ fun a => by simp [instrAbs, bRAbs],
      fun b => hoff _ fun a => by simp [instrAbs, workAbs], ?_⟩
    have hlab : listFn spec.ldCopy (fun _ => false) ∘ labAbs Lξ q L w R CopyWork CopyInstr =
        (fun _ => false) ∘ labAbs Lξ q L w R CopyWork CopyInstr :=
      funext fun i => hoff _ fun a => by simp [instrAbs, labAbs, jpWAbs, Wires.lab]
    rw [hlab]
    exact spec.ld_loads _ fun _ => rfl
  have h1 : (spec.amps.flatten.map (· ^ 2)).sum = 1 := by
    refine sum_sq_of_records (c := spec.copyC.seq spec.eraseC)
      (z := listFn spec.ldCopy fun _ => false) ?_
    rw [Circ.recs_seq, ← List.flatMap_id]
    refine List.rel_flatMap spec.erase_spec fun K a ha => ?_
    rw [List.forall₂_map_left_iff]
    exact ha.imp fun T g hT => hT _ hz
  have h2 : ∀ a : List ℝ, (((teleWeights n).flatMap fun t => a.map (· * t)).map (· ^ 2)).sum =
      (a.map (· ^ 2)).sum := by
    intro a
    have h3 := (teleWeights_weights n).2
    simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      Function.comp_def, mul_pow, List.sum_map_mul_right, List.sum_map_mul_left, h3, mul_one]
  rw [← h1, weights, List.flatMap_def, List.map_flatten, List.sum_flatten]
  simp only [h2, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]

/-- **The contract from the action on basis states.** Measurement-free copying and erasing
circuits satisfy the contract if on every clean input `copyG` maps `|z⟩` to exactly `|φ z⟩`, where
`φ z` is a correct copy of `z`, and `eraseG` maps `|φ z⟩` back to `|z⟩`. The gates may be
Hadamard or phase gates. If `eraseG` is the inverse circuit, its action follows by
`erase_acts_of_mul_eq_one`. -/
def ofActs (copyG eraseG ldCopy : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr)))
    (copyReady : Fin M → Bits CopyInstr → Prop)
    (φ : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr) →
      Bits (JPWAbs Lξ q L w R CopyWork CopyInstr))
    (copy_noT : ∀ g ∈ copyG, g.NoT) (erase_noT : ∀ g ∈ eraseG, g.NoT)
    (copy_frame : Frame copyG (CopyWire Lξ q L w R CopyWork CopyInstr))
    (copy_acts : ActsAs copyG (CopyClean grpOf copyReady) φ)
    (copied : ∀ z, CopyClean grpOf copyReady z → Copied grpOf m z (φ z))
    (erase_acts : ∀ z, CopyClean grpOf copyReady z → ∀ z',
      listOp eraseG z' (φ z) = if z' = z then 1 else 0)
    (ld_elem : ∀ g ∈ ldCopy, g.Elem) (ld_classical : ∀ g ∈ ldCopy, Classical g)
    (ld_frame : Frame ldCopy (fun v => (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
      (∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)))
    (ld_targets : ∀ g ∈ ldCopy, ∀ v ∈ g.targets,
      ∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)
    (ld_loads : ∀ z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr),
      (∀ a, z (instrAbs Lξ q L w R CopyWork CopyInstr a) = false) →
      copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
        (listFn ldCopy z ∘ instrAbs Lξ q L w R CopyWork CopyInstr)) :
    CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m where
  copyC := Circ.ofList copyG
  eraseC := Circ.ofList eraseG
  ldCopy := ldCopy
  copyReady := copyReady
  amps := [[1]]
  copy_noT := Circ.noT_ofList copy_noT
  erase_noT := Circ.noT_ofList erase_noT
  copy_frame := Level.USup.circOn_ofList copy_frame
  copy_spec := by
    intro K hK z hz z' h
    rw [Circ.recs_ofList, List.mem_singleton] at hK
    subst hK
    rw [copy_acts z hz z'] at h
    rw [(ite_ne_right_iff.1 h).1]
    exact copied z hz
  erase_spec := by
    simp only [Circ.recs_ofList, List.forall₂_cons, List.Forall₂.nil, and_true]
    intro z hz z'
    rw [copy_acts.mul_apply_right _ hz, erase_acts z hz, Complex.ofReal_one]
  ld_elem := ld_elem
  ld_classical := ld_classical
  ld_frame := ld_frame
  ld_targets := ld_targets
  ld_loads := ld_loads

/-- **The contract from classical gates.** A list of elementary `X`, CNOT and Toffoli gates whose
basis map copies the stored registers into the zero banks along the matching satisfies the
contract, with the reversed list as the erasing circuit. -/
def ofClassical (copyG ldCopy : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr)))
    (copyReady : Fin M → Bits CopyInstr → Prop)
    (copy_classical : ∀ g ∈ copyG, Classical g)
    (copy_frame : Frame copyG (CopyWire Lξ q L w R CopyWork CopyInstr))
    (copied : ∀ z, CopyClean grpOf copyReady z → Copied grpOf m z (listFn copyG z))
    (ld_elem : ∀ g ∈ ldCopy, g.Elem) (ld_classical : ∀ g ∈ ldCopy, Classical g)
    (ld_frame : Frame ldCopy (fun v => (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
      (∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)))
    (ld_targets : ∀ g ∈ ldCopy, ∀ v ∈ g.targets,
      ∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)
    (ld_loads : ∀ z : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr),
      (∀ a, z (instrAbs Lξ q L w R CopyWork CopyInstr a) = false) →
      copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
        (listFn ldCopy z ∘ instrAbs Lξ q L w R CopyWork CopyInstr)) :
    CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m :=
  have acts : ActsAs copyG (CopyClean grpOf copyReady) (listFn copyG) :=
    ActsAs.of_classical copy_classical fun _ _ => rfl
  ofActs copyG copyG.reverse ldCopy copyReady (listFn copyG)
    (fun g hg => (copy_classical g hg).noT)
    (fun g hg => (copy_classical g (List.mem_reverse.1 hg)).noT) copy_frame acts copied
    (erase_acts_of_mul_eq_one acts (listOp_reverse_mul_self copyG fun g hg =>
      Gate.isInvol_of_classical (copy_classical g hg)))
    ld_elem ld_classical ld_frame ld_targets ld_loads

end CopyEraseSpec

/-- Output phase-state operator on `JPWAbs`: prepares `⊗_{τ=1}^L |φ_{F_{ξ,τ}}⟩^{⊗ 3}` on `dstAbs`. -/
noncomputable def outPhaseStatesAbs
    (R : ℕ) (CopyWork CopyInstr : Type)
    [Fintype CopyWork] [DecidableEq CopyWork] [Fintype CopyInstr] [DecidableEq CopyInstr] :
    Matrix (Bits (JPWAbs Lξ q L w R CopyWork CopyInstr))
      (Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) ℂ :=
  phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
      zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labAbs Lξ q L w R CopyWork CopyInstr) τ))
        (z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d)) *
    listOp (jpWAbs Lξ q L w R CopyWork CopyInstr).hY

/-- Core teleportation + abstract copy/erase circuit on `JPWAbs`. -/
noncomputable def coreFeedAbs
    {grpOf : Bits (Fin Lξ) → Fin M} {m : Fin M → Fin (nEv q L) → Fin R × Fin R}
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))) :
    Circ (JPWAbs Lξ q L w R CopyWork CopyInstr) :=
  spec.copyC.seq
    ((Circ.feedWith (parAbs Lξ q L w R CopyWork CopyInstr)
      (bankRegAbs Lξ q L w R CopyWork CopyInstr)
      (Circ.wordCorr ldCorr (cMaskAbs Lξ q L w R CopyWork CopyInstr)
        (cBitAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr))).seq
      spec.eraseC)

/-- Complete Proposition 6.3 circuit on `JPWAbs` using an arbitrary `CopyEraseSpec`. -/
noncomputable def jpCircAbs
    {grpOf : Bits (Fin Lξ) → Fin M} {m : Fin M → Fin (nEv q L) → Fin R × Fin R}
    (spec : CopyEraseSpec (w := w) (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    (ldPar : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr)))
    (ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))) :
    Circ (JPWAbs Lξ q L w R CopyWork CopyInstr) :=
  (Circ.ofList (ldPar ++ spec.ldCopy)).seq
    (((Circ.ofList (jpWAbs Lξ q L w R CopyWork CopyInstr).hY).seq
      ((jpWAbs Lξ q L w R CopyWork CopyInstr).circ (coreFeedAbs spec ldCorr))).seq
      (Circ.ofList (ldPar ++ spec.ldCopy).reverse))

set_option maxHeartbeats 600000 in
/-- **Proposition 6.3 (`prop:joint-preparation`) for an arbitrary coherent copy/erase
implementation.** The contract `spec : CopyEraseSpec` takes a copying and an erasing circuit
without `T` and `T†` gates, the copying circuit using only the wires `CopyWire`. Beyond this it asks
only for their action on clean basis states. Their gates need not be classical, and they may contain
measurements. The two circuits together have at most `2 c_tof R w` Toffoli gates and at most
`2 c_op R w` operations, and use at most `c_work R w` scratch qubits and `c_instr R w`
copy-instruction bits.

For every measurement record, the circuit applies the map of the proposition with an amplitude in
`spec.weights (R * w)`: the amplitude `2^{-R w}` of the consumption times the amplitude with which
erasing after copying returns its input. For measurement-free circuits that undo each other exactly,
the second factor is one and the amplitudes are `teleWeights (R * w)`
(`CopyEraseSpec.weights_eq_teleWeights`).

The theorem also gives the reset of the parent register, the restoration of the auxiliary wires,
an elementary circuit, and explicit `O(R w)` bounds on the core operations, Toffoli gates,
auxiliary qubits and instruction bits. No `Bank.Router` is required. -/
theorem prop53_joint_preparation_abstract
    (hM : 0 < M) (hq : 0 < q) (hL : 0 < L)
    (hm : IsBank m)
    (spec : CopyEraseSpec (CopyWork := CopyWork) (CopyInstr := CopyInstr) grpOf m)
    {c_tof c_op c_work c_instr : ℕ}
    (hctof : spec.copyC.tofCount + spec.eraseC.tofCount ≤ 2 * (c_tof * (R * w)))
    (hcop : spec.copyC.opCount + spec.eraseC.opCount ≤ 2 * (c_op * (R * w)))
    (hcwork : Fintype.card CopyWork ≤ c_work * (R * w))
    (hcinstr : Fintype.card CopyInstr ≤ c_instr * (R * w))
    {ldPar : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))}
    {ldCorr : Bits (Fin (R * w + R * w)) → List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))}
    (hPar : ValidParLoaderAbs (L := L) (w := w) (R := R) posOf ldPar)
    (hCorr : ValidCorrLoaderAbs hw outerOf G m ldCorr)
    {B_c T_c : ℕ}
    (hBc : ∀ s, (ldCorr s).length ≤ B_c)
    (hTc : ∀ s, ((ldCorr s).map Gate.tof).sum ≤ T_c)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
      CleanAuxAbs (Lξ := Lξ) (q := q) (L := L) (w := w) (R := R)
        (CopyWork := CopyWork) (CopyInstr := CopyInstr) z) :
    let c := Circ.legal (jpCircAbs spec ldPar ldCorr)
    nEv q L ≤ R ∧
    RecordsAre c
      (selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
          (jpQ hw outerOf G m) *
        listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * E₀)
      (outPhaseStatesAbs outerOf grpOf posOf G R CopyWork CopyInstr * E₀)
      1 (spec.weights (R * w)) ∧
    (∀ z k, (outPhaseStatesAbs outerOf grpOf posOf G R CopyWork CopyInstr * E₀) z k ≠ 0 →
      z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
      CleanAuxAbs (Lξ := Lξ) (q := q) (L := L) (w := w) (R := R)
        (CopyWork := CopyWork) (CopyInstr := CopyInstr) z) ∧
    c.Elem ∧
    c.tofCount ≤ (12 + 2 * c_tof) * (R * w) +
      2 * ((ldPar.map Gate.tof).sum + (spec.ldCopy.map Gate.tof).sum + T_c) ∧
    c.opCount ≤ (117 + 6 * c_op) * (R * w) +
      6 * (ldPar.length + spec.ldCopy.length + B_c) ∧
    auxQubitsAbs q L w R CopyWork CopyInstr ≤ (10 + c_work + c_instr) * (R * w) ∧
    instrBitsAbs q w R CopyInstr ≤ (4 + c_instr) * (R * w) := by
  have hhR : nEv q L ≤ R := h_le_R_of_isBank hm hM
  have h1R : 1 ≤ R := by
    have : 1 ≤ nEv q L := by unfold nEv; nlinarith
    omega
  have hqR : q * q + 2 * q ≤ R := by
    have hq1 : 1 * (q * q + (q + q)) ≤ L * (q * q + (q + q)) := Nat.mul_le_mul_right _ hL
    unfold nEv at hhR; omega
  have hLR : L ≤ R := by
    have hq3 : 1 ≤ q * q + (q + q) := by nlinarith
    have h1 : L * 1 ≤ L * (q * q + (q + q)) := Nat.mul_le_mul_left _ hq3
    unfold nEv at hhR; omega
  have hR_le_Rw : R ≤ R * w := Nat.le_mul_of_pos_right R hw
  have h1_le_Rw : 1 ≤ R * w := le_trans h1R hR_le_Rw
  set W := jpWAbs Lξ q L w R CopyWork CopyInstr
  set ld := ldPar ++ spec.ldCopy with hlddef
  have hcl_ld : ∀ g ∈ ld, Classical g := fun g hg => by
    rcases List.mem_append.1 hg with h1 | h2
    · exact hPar.classical g h1
    · exact spec.ld_classical g h2
  have hld_off : ∀ z v, (∀ p, W.pI p ≠ v) → (∀ a, instrAbs Lξ q L w R CopyWork CopyInstr a ≠ v) →
      listFn ld z v = z v := fun z v h1 h2 =>
    listFn_apply_of_not_target z v fun g hg htv => by
      rcases List.mem_append.1 hg with hg1 | hg2
      · obtain ⟨p, hp⟩ := hPar.targets g hg1 v htv; exact h1 p hp
      · obtain ⟨a, ha⟩ := spec.ld_targets g hg2 v htv; exact h2 a ha
  have hld_lab : ∀ z i, listFn ld z (labAbs Lξ q L w R CopyWork CopyInstr i) =
      z (labAbs Lξ q L w R CopyWork CopyInstr i) := fun z i =>
    hld_off z _ (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, labAbs, jpWAbs, Wires.lab])
  have hld_par : ∀ z i, listFn ld z (parAbs Lξ q L w R CopyWork CopyInstr i) =
      z (parAbs Lξ q L w R CopyWork CopyInstr i) := fun z i =>
    hld_off z _ (fun _ => by simp [W, jpWAbs, Wires.pI, parAbs]) (fun _ => by simp [instrAbs, parAbs])
  have hld_dst : ∀ z c d β, listFn ld z (dstAbs Lξ q L w R CopyWork CopyInstr c d β) =
      z (dstAbs Lξ q L w R CopyWork CopyInstr c d β) := fun z c d β =>
    hld_off z _ (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, dstAbs, jpWAbs, Wires.yW])
  have hld_frame : Frame ld (fun v => (∃ i, labAbs Lξ q L w R CopyWork CopyInstr i = v) ∨
      (∃ p, W.pI p = v) ∨ (∃ a, instrAbs Lξ q L w R CopyWork CopyInstr a = v)) := by
    intro g hg v hv
    rcases List.mem_append.1 hg with h1 | h2
    · rcases hPar.frame g h1 v hv with hL | hP
      · exact Or.inl hL
      · exact Or.inr (Or.inl hP)
    · rcases spec.ld_frame g h2 v hv with hL | hI
      · exact Or.inl hL
      · exact Or.inr (Or.inr hI)
  -- On a correct copy, the phase of the bank matrix is the joint phase of the stored registers
  have hcopy_phase : ∀ z z' : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr), Copied grpOf m z z' →
      sgn (zquad (jpQ hw outerOf G m (z' ∘ labAbs Lξ q L w R CopyWork CopyInstr))
        (z' ∘ bankRegAbs Lξ q L w R CopyWork CopyInstr)) =
      sgn (W.jointPh (jpData outerOf grpOf G) z) := by
    rintro z z' ⟨hlab, hzL, hzR⟩
    rw [hlab]
    congr 1
    unfold jpQ jpFhat
    rw [zquad_blockQ]
    have hcast : ∀ p : Fin (R * w),
        bankRegAbs Lξ q L w R CopyWork CopyInstr (Fin.castAdd (R * w) p) =
          bLAbs Lξ q L w R CopyWork CopyInstr (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2 :=
      fun p => by simp [bankRegAbs, Fin.append_left]
    have hnat : ∀ p : Fin (R * w),
        bankRegAbs Lξ q L w R CopyWork CopyInstr (Fin.natAdd (R * w) p) =
          bRAbs Lξ q L w R CopyWork CopyInstr (finProdFinEquiv.symm p).1
            (finProdFinEquiv.symm p).2 :=
      fun p => by unfold bankRegAbs; rw [Fin.append_right]
    have hsum_eq :
        zbil (BatchW.Fhat (oneTile (nEv q L) w hw) m
            (bankData (evE q L) G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))))
          (z' ∘ bankRegAbs Lξ q L w R CopyWork CopyInstr ∘ Fin.castAdd (R * w))
          (z' ∘ bankRegAbs Lξ q L w R CopyWork CopyInstr ∘ Fin.natAdd (R * w)) =
        ∑ p : Fin R × Fin w, ∑ p' : Fin R × Fin w,
          BatchW.Fhat0 (oneTile (nEv q L) w hw) m
            (bankData (evE q L) G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))) p p' *
            bv (z' (bLAbs Lξ q L w R CopyWork CopyInstr p.1 p.2)) *
            bv (z' (bRAbs Lξ q L w R CopyWork CopyInstr p'.1 p'.2)) := by
      unfold zbil
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← finProdFinEquiv.sum_comp]
      refine Finset.sum_congr rfl fun p' _ => ?_
      simp only [Function.comp_apply, hcast, hnat, BatchW.Fhat, Equiv.symm_apply_apply]
    show zbil (BatchW.Fhat (oneTile (nEv q L) w hw) m
          (bankData (evE q L) G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))))
        (z' ∘ bankRegAbs Lξ q L w R CopyWork CopyInstr ∘ Fin.castAdd (R * w))
        (z' ∘ bankRegAbs Lξ q L w R CopyWork CopyInstr ∘ Fin.natAdd (R * w)) = _
    rw [hsum_eq]
    rw [BatchW.bank_phase (oneTile (nEv q L) w hw) m
      (bankData (evE q L) G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))) hm
      (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
      (fun p => bv (z' (bLAbs Lξ q L w R CopyWork CopyInstr p.1 p.2)))
      (fun p => bv (z' (bRAbs Lξ q L w R CopyWork CopyInstr p.1 p.2)))
      (fun e b => bv (z (W.sW (evE q L e).1 (evE q L e).2 (Fin.castAdd w b))))
      (fun e b => bv (z (W.sW (evE q L e).1 (evE q L e).2 (Fin.natAdd w b))))
      (fun p => hzL p.1 p.2) (fun p => hzR p.1 p.2)]
    have htile : ∀ (e : Fin (nEv q L)) (i j : Fin w),
        BatchW.tileOf (oneTile (nEv q L) w hw)
          (bankData (evE q L) G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)))
          (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)) e i j =
        encVal (fun p => G (outerOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
          (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr)) p (evE q L e).1)
          (evE q L e).2 i j := by
      intro e i j
      simp only [BatchW.tileOf, oneTile, Equiv.ofBijective_apply, tileMat, Fin.val_zero, zero_mul,
        zero_add, i.isLt, j.isLt, and_self, dite_true, Fin.eta, bankData]
    simp_rw [htile]
    unfold Wires.jointPh jpData
    rw [← (evE q L).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k' _ => ?_
    simp only [Equiv.apply_symm_apply, zquad_blockQ, zbil, Function.comp_apply]
    rfl
  -- Records of coreFeedAbs
  have hcore_rec : ∀ (Y : Matrix (Bits (JPWAbs Lξ q L w R CopyWork CopyInstr)) Kc ℂ),
      (∀ z k, Y z k ≠ 0 →
        z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
        (∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) = false) ∧
        spec.copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
          (z ∘ instrAbs Lξ q L w R CopyWork CopyInstr) ∧
        (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) ∧
        z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false) →
      RecordsAre (coreFeedAbs spec ldCorr)
        (selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
            (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * Y)
        (phOp (W.jointPh (jpData outerOf grpOf G)) * Y)
        1 (spec.weights (R * w)) := by
    intro Y hY
    have hYc : ∀ z k, Y z k ≠ 0 → CopyClean grpOf spec.copyReady z := fun z k hz =>
      ⟨(hY z k hz).2.1, (hY z k hz).2.2.1, (hY z k hz).2.2.2.1, (hY z k hz).2.2.2.2.1⟩
    have hU : ∀ v, CopyWire Lξ q L w R CopyWork CopyInstr v →
        (∀ i, v ≠ parAbs Lξ q L w R CopyWork CopyInstr i) ∧
        (∀ i, v ≠ cMaskAbs Lξ q L w R CopyWork CopyInstr i) ∧
        v ≠ cBitAbs Lξ q L w R CopyWork CopyInstr := by
      rintro v (⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;>
        refine ⟨fun _ => ?_, fun _ => ?_, ?_⟩ <;>
        simp [bLAbs, bRAbs, workAbs, instrAbs, parAbs, labAbs, cMaskAbs, cBitAbs, jpWAbs,
          Wires.sW, Wires.lab]
    set P : Bits (JPWAbs Lξ q L w R CopyWork CopyInstr) → Prop := fun z =>
      (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) ∧
      z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false
    have hcorr : CorrValid (wordCorr ldCorr (cMaskAbs Lξ q L w R CopyWork CopyInstr)
        (cBitAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr))
        (labAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr)
        (jpQ hw outerOf G m) P := by
      refine wordCorr_valid hCorr.classical fun s z hz => ?_
      obtain ⟨hm1, hb1⟩ := hCorr.loads s z hz.1 hz.2
      refine ⟨hm1, hb1, funext fun j => ?_⟩
      refine listFn_apply_of_not_target z (bankRegAbs Lξ q L w R CopyWork CopyInstr j)
        fun g hg hv => ?_
      rcases hCorr.targets s g hg _ hv with ⟨i, hi⟩ | h0
      · by_cases hj : (j : ℕ) < R * w <;>
          simp [cMaskAbs, bankRegAbs, Fin.append, Fin.addCases, hj, bLAbs, bRAbs] at hi
      · by_cases hj : (j : ℕ) < R * w <;>
          simp [cBitAbs, bankRegAbs, Fin.append, Fin.addCases, hj, bLAbs, bRAbs] at h0
    -- The Hadamard gates on the parent register do not change the clean copy wires
    have hHY : ∀ z k, (listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * Y) z k ≠ 0 →
        CopyClean grpOf spec.copyReady z := by
      refine supp_listOp_mul (frame_hReg _) (fun z z' hzz => ?_) hYc
      have e : ∀ v, CopyWire Lξ q L w R CopyWork CopyInstr v → z v = z' v := fun v hv =>
        hzz v fun ⟨i, hi⟩ => (hU v hv).1 i hi.symm
      have e1 : z ∘ labAbs Lξ q L w R CopyWork CopyInstr =
          z' ∘ labAbs Lξ q L w R CopyWork CopyInstr := funext fun i => e _ (.inl ⟨i, rfl⟩)
      have e2 : ∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) =
          z' (bLAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => e _ (.inr (.inl ⟨r, b, rfl⟩))
      have e3 : ∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) =
          z' (bRAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => e _ (.inr (.inr (.inl ⟨r, b, rfl⟩)))
      have e4 : ∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) =
          z' (workAbs Lξ q L w R CopyWork CopyInstr a) :=
        fun a => e _ (.inr (.inr (.inr (.inr (.inl ⟨a, rfl⟩)))))
      have e5 : z ∘ instrAbs Lξ q L w R CopyWork CopyInstr =
          z' ∘ instrAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun a => e _ (.inr (.inr (.inr (.inr (.inr ⟨a, rfl⟩)))))
      simp only [CopyClean, e1, e2, e3, e4, e5]
    unfold coreFeedAbs
    refine recordsAre_seq_of_records
      (((List.forall₂_and_left _ _).2 ⟨fun K hK => hK, spec.erase_spec⟩).imp ?_)
    rintro K a ⟨hK, ha⟩
    -- Copying commutes with the preparation of the parent phase state
    have hin : K * (selQ (labAbs Lξ q L w R CopyWork CopyInstr)
          (parAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * Y) =
        selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
          (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * (K * Y) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ K Y,
        ← recs_comm_listOp spec.copy_frame hK (frame_hReg _)
          (fun v hv ⟨i, hi⟩ => (hU v hv).1 i hi.symm), Matrix.mul_assoc K]
      unfold selQ
      refine (mono_id_mul_op_mul hHY fun z hz z' h => ?_).symm
      have e1 := (spec.copy_spec K hK z hz z' h).1
      have e2 : z' ∘ parAbs Lξ q L w R CopyWork CopyInstr =
          z ∘ parAbs Lξ q L w R CopyWork CopyInstr := funext fun i =>
        recs_apply_off spec.copy_frame hK h _ fun hv => (hU _ hv).1 i rfl
      simp only [e1, e2]
    have hKY : ∀ z k, (K * Y) z k ≠ 0 →
        z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧ P z := by
      refine supp_op_mul hY fun z hz z' h => ?_
      have e := recs_apply_off spec.copy_frame hK h
      refine ⟨funext fun i => (e _ fun hv => (hU _ hv).1 i rfl).trans (congrFun hz.1 i),
        fun i => (e _ fun hv => (hU _ hv).2.1 i rfl).trans (hz.2.2.2.2.2.1 i),
        (e _ fun hv => (hU _ hv).2.2 rfl).trans hz.2.2.2.2.2.2⟩
    have hmid := RecordsAre.feedWith feedWires_abs (jpQ hw outerOf G m) hcorr hKY
    -- The phase of the bank matrix is constant on the copy, so it passes to the input
    have hphase : selQ (labAbs Lξ q L w R CopyWork CopyInstr)
          (bankRegAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) * (K * Y) =
        K * (phOp (W.jointPh (jpData outerOf grpOf G)) * Y) := by
      unfold selQ phOp
      exact mono_id_mul_op_mul hYc fun z hz z' h =>
        hcopy_phase z z' (spec.copy_spec K hK z hz z' h)
    have herase : RecordsAre spec.eraseC
        (selQ (labAbs Lξ q L w R CopyWork CopyInstr)
          (bankRegAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) * (K * Y))
        (phOp (W.jointPh (jpData outerOf grpOf G)) * Y) (1 : Matrix Kc Kc ℂ) a := by
      rw [hphase]
      refine ha.imp fun T g hT => ?_
      rw [← Matrix.mul_assoc, Matrix.mul_one]
      exact op_mul_eq_smul (supp_mono_id_mul hYc) hT
    have hall := hmid.seq herase
    rw [Matrix.one_mul] at hall
    exact hall.congr_in hin.symm
  -- Full records of jpCircAbs
  have hrec_raw : RecordsAre (jpCircAbs spec ldPar ldCorr)
      (selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
          (jpQ hw outerOf G m) *
        listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * E₀)
      (outPhaseStatesAbs outerOf grpOf posOf G R CopyWork CopyInstr * E₀)
      1 (spec.weights (R * w)) := by
    have hld_hPar_comm : listOp ld * listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) =
        listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * listOp ld := by
      apply listOp_comm_of_disjoint hld_frame (frame_hReg _)
      rintro v (⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨a, rfl⟩) ⟨j, hj⟩
      · simp [labAbs, jpWAbs, Wires.lab, parAbs] at hj
      · simp [W, jpWAbs, Wires.pI, parAbs] at hj
      · simp [instrAbs, parAbs] at hj
    have hld_selQ_comm : listOp ld * selQ (labAbs Lξ q L w R CopyWork CopyInstr)
          (parAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) =
        selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
          (jpQ hw outerOf G m) * listOp ld := by
      rw [listOp_classical _ hcl_ld]
      unfold selQ
      rw [mono_mul_mono, mono_mul_mono]
      congr 1
      funext z
      have e1 : listFn ld z ∘ labAbs Lξ q L w R CopyWork CopyInstr =
          z ∘ labAbs Lξ q L w R CopyWork CopyInstr := funext (hld_lab z)
      have e2 : listFn ld z ∘ parAbs Lξ q L w R CopyWork CopyInstr =
          z ∘ parAbs Lξ q L w R CopyWork CopyInstr := funext (hld_par z)
      simp only [Function.comp_apply, id, e1, e2, mul_one, one_mul]
    set E₁ := listOp ld * E₀ with hE₁def
    have hE₁ : ∀ z k, E₁ z k ≠ 0 →
        z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
        W.Clean z ∧
        (∀ p, z (W.pI p) = decide (p = posOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))) ∧
        (∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) = false) ∧
        spec.copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
          (z ∘ instrAbs Lξ q L w R CopyWork CopyInstr) ∧
        (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) ∧
        z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false := by
      intro z k hz
      obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl_ld hz
      obtain ⟨hpar0, hcl0⟩ := hE z₀ k hz₀
      have hPar_off : ∀ v, (∀ p, W.pI p ≠ v) → listFn ldPar z₀ v = z₀ v := fun v hv =>
        listFn_apply_of_not_target z₀ v fun g hg htv => let ⟨p, hp⟩ := hPar.targets g hg v htv; hv p hp
      have hCopy_off : ∀ y v, (∀ a, instrAbs Lξ q L w R CopyWork CopyInstr a ≠ v) →
          listFn spec.ldCopy y v = y v := fun y v hv =>
        listFn_apply_of_not_target y v fun g hg htv =>
          let ⟨a, ha⟩ := spec.ld_targets g hg v htv; hv a ha
      have hlab1 : listFn ldPar z₀ ∘ labAbs Lξ q L w R CopyWork CopyInstr =
          z₀ ∘ labAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun i => hPar_off _ fun _ => W.ne_of (by simp)
      have hlab2 : listFn ld z₀ ∘ labAbs Lξ q L w R CopyWork CopyInstr =
          z₀ ∘ labAbs Lξ q L w R CopyWork CopyInstr := funext (hld_lab z₀)
      refine ⟨funext fun i => by rw [Function.comp_apply, hld_par z₀ i]; exact congrFun hpar0 i,
        ⟨fun a => by rw [hld_off z₀ (W.rF a) (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, W, jpWAbs, Wires.rF])]; exact hcl0.1.1 a,
         fun b => by rw [hld_off z₀ (W.cF b) (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, W, jpWAbs, Wires.cF])]; exact hcl0.1.2.1 b,
         fun p => by rw [hld_off z₀ (W.t1 p) (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, W, jpWAbs, Wires.t1])]; exact hcl0.1.2.2.1 p,
         fun p => by rw [hld_off z₀ (W.t2 p) (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, W, jpWAbs, Wires.t2])]; exact hcl0.1.2.2.2.1 p,
         fun c k' β => by rw [hld_off z₀ (W.sW c k' β) (fun _ => W.ne_of (by simp)) (fun _ => by simp [instrAbs, W, jpWAbs, Wires.sW])]; exact hcl0.1.2.2.2.2 c k' β⟩,
        fun p => by
          rw [hlab2, hlddef, listFn_append, Function.comp_apply,
            hCopy_off _ _ (fun _ => by simp [instrAbs, W, jpWAbs, Wires.pI])]
          exact hPar.loads z₀ hcl0.2.1 p,
        fun r b => by rw [hld_off z₀ _ (fun _ => by simp [W, jpWAbs, Wires.pI, bLAbs]) (fun _ => by simp [instrAbs, bLAbs])]; exact hcl0.2.2.1 r b,
        fun r b => by rw [hld_off z₀ _ (fun _ => by simp [W, jpWAbs, Wires.pI, bRAbs]) (fun _ => by simp [instrAbs, bRAbs])]; exact hcl0.2.2.2.1 r b,
        fun a => by rw [hld_off z₀ _ (fun _ => by simp [W, jpWAbs, Wires.pI, workAbs]) (fun _ => by simp [instrAbs, workAbs])]; exact hcl0.2.2.2.2.2.2.1 a,
        by
          rw [hlab2, hlddef, listFn_append, ← hlab1]
          exact spec.ld_loads (listFn ldPar z₀) fun a => by
            rw [hPar_off _ (fun _ => by simp [W, jpWAbs, Wires.pI, instrAbs])]
            exact hcl0.2.2.2.2.2.2.2 a,
        fun i => by rw [hld_off z₀ _ (fun _ => by simp [W, jpWAbs, Wires.pI, cMaskAbs]) (fun _ => by simp [instrAbs, cMaskAbs])]; exact hcl0.2.2.2.2.1 i,
        by rw [hld_off z₀ _ (fun _ => by simp [W, jpWAbs, Wires.pI, cBitAbs]) (fun _ => by simp [instrAbs, cBitAbs])]; exact hcl0.2.2.2.2.2.1⟩
    have hInd_fwd : Indep W.Own (fun z =>
        z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
        (∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) = false) ∧
        (∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) = false) ∧
        spec.copyReady (grpOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))
          (z ∘ instrAbs Lξ q L w R CopyWork CopyInstr) ∧
        (∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = false) ∧
        z (cBitAbs Lξ q L w R CopyWork CopyInstr) = false) := by
      intro z z' hzz
      have eLab : z ∘ labAbs Lξ q L w R CopyWork CopyInstr = z' ∘ labAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun i => hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
      have ePar : z ∘ parAbs Lξ q L w R CopyWork CopyInstr = z' ∘ parAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, parAbs] at ha
      have ebL : ∀ r b, z (bLAbs Lξ q L w R CopyWork CopyInstr r b) =
          z' (bLAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, bLAbs] at ha
      have ebR : ∀ r b, z (bRAbs Lξ q L w R CopyWork CopyInstr r b) =
          z' (bRAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, bRAbs] at ha
      have ewk : ∀ a, z (workAbs Lξ q L w R CopyWork CopyInstr a) =
          z' (workAbs Lξ q L w R CopyWork CopyInstr a) :=
        fun a => hzz _ fun ⟨_, ha⟩ => by simp [W, jpWAbs, workAbs] at ha
      have eins : z ∘ instrAbs Lξ q L w R CopyWork CopyInstr =
          z' ∘ instrAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun a => hzz _ fun ⟨_, ha⟩ => by simp [W, jpWAbs, instrAbs] at ha
      have ecM : ∀ i, z (cMaskAbs Lξ q L w R CopyWork CopyInstr i) =
          z' (cMaskAbs Lξ q L w R CopyWork CopyInstr i) :=
        fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, cMaskAbs] at ha
      have ecB : z (cBitAbs Lξ q L w R CopyWork CopyInstr) =
          z' (cBitAbs Lξ q L w R CopyWork CopyInstr) :=
        hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, cBitAbs] at ha
      simp only [eLab, ePar, ebL, ebR, ewk, eins, ecM, ecB]
    have hY_core := supp_listOp_mul W.fwd_frame hInd_fwd
      (supp_listOp_mul W.hY_frame hInd_fwd fun z k hz =>
        let h := hE₁ z k hz
        ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩)
    have hcore := hcore_rec (listOp W.fwd * (listOp W.hY * E₁)) hY_core
    have hcomm_par : listOp W.fwd * (listOp W.hY *
        (selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
            (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * E₁)) =
        selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
            (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) *
          (listOp W.fwd * (listOp W.hY * E₁)) := by
      have hcomm_own : ∀ {gs : List (Gate (JPWAbs Lξ q L w R CopyWork CopyInstr))}, Frame gs W.Own →
          listOp gs * (selQ (labAbs Lξ q L w R CopyWork CopyInstr)
              (parAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) *
            listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr))) =
          selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
              (jpQ hw outerOf G m) *
            listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * listOp gs := by
        intro gs hgs
        have ha : listOp gs * selQ (labAbs Lξ q L w R CopyWork CopyInstr)
              (parAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) =
            selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
              (jpQ hw outerOf G m) * listOp gs := by
          unfold selQ
          refine (mono_id_comm_listOp hgs ?_).symm
          intro z z' hzz
          have hl : z ∘ labAbs Lξ q L w R CopyWork CopyInstr =
              z' ∘ labAbs Lξ q L w R CopyWork CopyInstr :=
            funext fun i => hzz _ fun ⟨a, ha⟩ => W.ne_of (by simp) ha
          have hr : z ∘ parAbs Lξ q L w R CopyWork CopyInstr =
              z' ∘ parAbs Lξ q L w R CopyWork CopyInstr :=
            funext fun i => hzz _ fun ⟨a, ha⟩ => by simp [W, jpWAbs, parAbs] at ha
          simp only [hl, hr]
        have hb : listOp gs * listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) =
            listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * listOp gs :=
          listOp_comm_of_disjoint hgs (frame_hReg _) fun v ⟨a, ha⟩ ⟨i, hi⟩ => by
            have : parAbs Lξ q L w R CopyWork CopyInstr i = W.e (.inr a) := hi.trans ha.symm
            simp [W, jpWAbs, parAbs] at this
        rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, hb, ← Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (listOp W.hY), hcomm_own W.hY_frame, Matrix.mul_assoc,
        ← Matrix.mul_assoc (listOp W.fwd), hcomm_own W.fwd_frame, Matrix.mul_assoc]
    have hsup := W.records_states_change (jpData outerOf grpOf G)
      (fun z k hz => ⟨(hE₁ z k hz).2.1, posOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr),
        (hE₁ z k hz).2.2.1⟩)
      (hcore.congr_in hcomm_par.symm)
    unfold jpCircAbs
    apply RecordsAre.ofList_seq
    have hin_ld : selQ (labAbs Lξ q L w R CopyWork CopyInstr) (parAbs Lξ q L w R CopyWork CopyInstr)
          (jpQ hw outerOf G m) *
        listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * E₁ =
        listOp ld * (selQ (labAbs Lξ q L w R CopyWork CopyInstr)
          (parAbs Lξ q L w R CopyWork CopyInstr) (jpQ hw outerOf G m) *
          listOp (hReg (parAbs Lξ q L w R CopyWork CopyInstr)) * E₀) := by
      rw [hE₁def, ← Matrix.mul_assoc (listOp ld), ← Matrix.mul_assoc (listOp ld), hld_selQ_comm,
        Matrix.mul_assoc _ (listOp ld), hld_hPar_comm]
      simp only [Matrix.mul_assoc]
    have hseq := RecordsAre.seq_ofList (gs := ld.reverse) (hsup.congr_in hin_ld)
    refine hseq.congr_out ?_
    rw [Matrix.mul_one, Matrix.mul_one]
    have hcomm_hY : listOp W.hY * listOp ld = listOp ld * listOp W.hY := by
      symm
      apply listOp_comm_of_disjoint hld_frame W.frame_hY
      rintro v (⟨i, rfl⟩ | ⟨p, rfl⟩ | ⟨a, rfl⟩) ⟨c, d, β, hβ⟩
      · exact W.ne_of (by simp) hβ.symm
      · exact W.ne_of (by simp) hβ.symm
      · simp [instrAbs, W, jpWAbs, Wires.yW] at hβ
    have hdest_eq : phOp (W.destPh (jpData outerOf grpOf G)) * (listOp W.hY * E₁) =
        phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
          zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labAbs Lξ q L w R CopyWork CopyInstr) τ))
            (z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d)) * (listOp W.hY * E₁) := by
      unfold phOp
      apply mono_id_mul_congr
      intro z k hzk
      have hpI := supp_listOp_mul W.frame_hY
        (fun z₁ z₂ hzz => by
          have ep : ∀ p, z₁ (W.pI p) = z₂ (W.pI p) :=
            fun p => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
          have el : z₁ ∘ labAbs Lξ q L w R CopyWork CopyInstr =
              z₂ ∘ labAbs Lξ q L w R CopyWork CopyInstr :=
            funext fun i => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
          simp only [ep, el])
        (fun z' k' hz' => (hE₁ z' k' hz').2.2.1) z k hzk
      congr 1
      unfold Wires.destPh jpData selMat
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single (posOf (z ∘ labAbs Lξ q L w R CopyWork CopyInstr))]
      · rw [hpI, decide_eq_true rfl, bv_true, one_mul]; rfl
      · intro p _ hp; rw [hpI p, decide_eq_false hp, bv_false, zero_mul]
      · simp
    rw [hdest_eq, hE₁def, ← Matrix.mul_assoc (listOp W.hY), hcomm_hY, Matrix.mul_assoc (listOp ld)]
    have hcl_ld_rev : ∀ g ∈ ld.reverse, Classical g := fun g hg => hcl_ld g (List.mem_reverse.1 hg)
    have hcomm_ph : listOp ld.reverse *
        phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
          zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labAbs Lξ q L w R CopyWork CopyInstr) τ))
            (z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d)) * listOp ld =
        phOp (fun z => ∑ τ : Fin L, ∑ d : Fin 3,
          zquad (blockQ (selMat outerOf grpOf posOf G (z ∘ labAbs Lξ q L w R CopyWork CopyInstr) τ))
            (z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d)) := by
      rw [listOp_classical _ hcl_ld_rev, listOp_classical _ hcl_ld]
      unfold phOp
      rw [mono_mul_mono, mono_mul_mono]
      congr 1
      · funext z; exact listFn_reverse_apply _ z
      · funext z
        have e1 : listFn ld z ∘ labAbs Lξ q L w R CopyWork CopyInstr =
            z ∘ labAbs Lξ q L w R CopyWork CopyInstr := funext (hld_lab z)
        have e2 : ∀ τ d, listFn ld z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d =
            z ∘ dstAbs Lξ q L w R CopyWork CopyInstr τ d := fun τ d => funext (hld_dst z τ d)
        simp only [Function.comp_apply, id, e1, e2, mul_one, one_mul]
    rw [← Matrix.mul_assoc (listOp ld.reverse), ← Matrix.mul_assoc _ (listOp ld), hcomm_ph]
    unfold outPhaseStatesAbs
    rw [Matrix.mul_assoc]
  -- NoT / Elem
  have hnoT : (jpCircAbs spec ldPar ldCorr).NoT := by
    have hldN : ∀ g ∈ ld, g.NoT := fun g hg => by
      rcases List.mem_append.1 hg with h1 | h2
      · exact (hPar.elem g h1).noT
      · exact (spec.ld_elem g h2).noT
    have hfeedN : (Circ.feedWith (parAbs Lξ q L w R CopyWork CopyInstr)
        (bankRegAbs Lξ q L w R CopyWork CopyInstr)
        (Circ.wordCorr ldCorr (cMaskAbs Lξ q L w R CopyWork CopyInstr)
          (cBitAbs Lξ q L w R CopyWork CopyInstr)
          (bankRegAbs Lξ q L w R CopyWork CopyInstr))).NoT := by
      unfold Circ.feedWith
      refine (Circ.noT_ofList fun g hg => ?_).seq
        (Circ.noT_measRegReset _ _ _ fun s => Circ.noT_ofList fun g hg => ?_)
      · simp only [Circ.cxReg, List.map_map, List.mem_map] at hg
        obtain ⟨_, -, rfl⟩ := hg; trivial
      · simp only [Circ.wordCorr, Circ.wordApply, List.mem_append, List.mem_reverse, List.mem_map,
          List.mem_singleton] at hg
        rcases hg with ((hg | (⟨_, -, rfl⟩ | rfl)) | hg)
        · exact (hCorr.elem s g hg).noT
        · trivial
        · trivial
        · exact (hCorr.elem s g hg).noT
    have hcoreN : (coreFeedAbs spec ldCorr).NoT :=
      spec.copy_noT.seq (hfeedN.seq spec.erase_noT)
    have hYN : (Circ.ofList W.hY).NoT :=
      Circ.noT_ofList fun g hg => by obtain ⟨_, rfl⟩ := W.hY_gates g hg; trivial
    have hWN : (W.circ (coreFeedAbs spec ldCorr)).NoT :=
      (Circ.noT_ofList fun g hg => (W.fwd_classical g hg).noT).seq
        (hcoreN.seq (Circ.noT_ofList fun g hg =>
          (W.fwd_classical g (List.mem_reverse.1 hg)).noT))
    unfold jpCircAbs
    exact (Circ.noT_ofList hldN).seq
      ((hYN.seq hWN).seq (Circ.noT_ofList fun g hg => hldN g (List.mem_reverse.1 hg)))
  -- Output support
  have hout : ∀ z k, (outPhaseStatesAbs outerOf grpOf posOf G R CopyWork CopyInstr * E₀) z k ≠ 0 →
      z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
      CleanAuxAbs (Lξ := Lξ) (q := q) (L := L) (w := w) (R := R)
        (CopyWork := CopyWork) (CopyInstr := CopyInstr) z := by
    intro z k hz
    unfold outPhaseStatesAbs at hz
    rw [Matrix.mul_assoc] at hz
    have hInd_hY : Indep (fun v => ∃ c d β, W.yW c d β = v)
        (fun z => z ∘ parAbs Lξ q L w R CopyWork CopyInstr = bzero ∧
          CleanAuxAbs (Lξ := Lξ) (q := q) (L := L) (w := w) (R := R)
            (CopyWork := CopyWork) (CopyInstr := CopyInstr) z) := by
      intro z₁ z₂ hzz
      have ePar : z₁ ∘ parAbs Lξ q L w R CopyWork CopyInstr = z₂ ∘ parAbs Lξ q L w R CopyWork CopyInstr :=
        funext fun i => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, parAbs] at hβ
      have eClean : W.Clean z₁ ↔ W.Clean z₂ := by
        have erF : ∀ a, z₁ (W.rF a) = z₂ (W.rF a) := fun a => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
        have ecF : ∀ b, z₁ (W.cF b) = z₂ (W.cF b) := fun b => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
        have et1 : ∀ p, z₁ (W.t1 p) = z₂ (W.t1 p) := fun p => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
        have et2 : ∀ p, z₁ (W.t2 p) = z₂ (W.t2 p) := fun p => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
        have esW : ∀ c k' β, z₁ (W.sW c k' β) = z₂ (W.sW c k' β) :=
          fun c k' β => hzz _ fun ⟨c', d, β', hβ⟩ => W.ne_of (by simp) hβ
        simp only [Wires.Clean, erF, ecF, et1, et2, esW]
      have epI : ∀ p, z₁ (W.pI p) = z₂ (W.pI p) := fun p => hzz _ fun ⟨c, d, β, hβ⟩ => W.ne_of (by simp) hβ
      have ebL : ∀ r b, z₁ (bLAbs Lξ q L w R CopyWork CopyInstr r b) = z₂ (bLAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, bLAbs] at hβ
      have ebR : ∀ r b, z₁ (bRAbs Lξ q L w R CopyWork CopyInstr r b) = z₂ (bRAbs Lξ q L w R CopyWork CopyInstr r b) :=
        fun r b => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, bRAbs] at hβ
      have ecM : ∀ i, z₁ (cMaskAbs Lξ q L w R CopyWork CopyInstr i) = z₂ (cMaskAbs Lξ q L w R CopyWork CopyInstr i) :=
        fun i => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, cMaskAbs] at hβ
      have ecB : z₁ (cBitAbs Lξ q L w R CopyWork CopyInstr) = z₂ (cBitAbs Lξ q L w R CopyWork CopyInstr) :=
        hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, cBitAbs] at hβ
      have ewk : ∀ a, z₁ (workAbs Lξ q L w R CopyWork CopyInstr a) = z₂ (workAbs Lξ q L w R CopyWork CopyInstr a) :=
        fun a => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, workAbs] at hβ
      have eins : ∀ a, z₁ (instrAbs Lξ q L w R CopyWork CopyInstr a) = z₂ (instrAbs Lξ q L w R CopyWork CopyInstr a) :=
        fun a => hzz _ fun ⟨c, d, β, hβ⟩ => by simp [W, jpWAbs, Wires.yW, instrAbs] at hβ
      dsimp only [W] at eClean epI
      simp only [ePar, CleanAuxAbs, eClean, epI, ebL, ebR, ecM, ecB, ewk, eins]
    exact supp_mono_id_mul (supp_listOp_mul W.frame_hY hInd_hY hE) z k hz
  -- Resource bounds
  have htof_wc : ∀ s, ((wordCorr ldCorr (cMaskAbs Lξ q L w R CopyWork CopyInstr)
      (cBitAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr) s).map
      Gate.tof).sum ≤ 2 * T_c := by
    intro s
    have hwa : ((wordApply (cMaskAbs Lξ q L w R CopyWork CopyInstr)
        (cBitAbs Lξ q L w R CopyWork CopyInstr)
        (bankRegAbs Lξ q L w R CopyWork CopyInstr)).map Gate.tof).sum = 0 := by
      unfold wordApply
      rw [List.map_append, List.sum_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof, add_zero]
      exact List.sum_eq_zero fun n hn => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hn; rfl
    simp only [wordCorr, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, hwa]
    have := hTc s; omega
  have htof_core : (coreFeedAbs spec ldCorr).tofCount ≤ 2 * (c_tof * (R * w)) + 2 * T_c := by
    unfold coreFeedAbs
    simp only [Circ.tofCount_seq]
    have hf := tofCount_feedWith_le (parAbs Lξ q L w R CopyWork CopyInstr)
      (bankRegAbs Lξ q L w R CopyWork CopyInstr) _ (2 * T_c) htof_wc
    omega
  have htof_leg : (Circ.legal (jpCircAbs spec ldPar ldCorr)).tofCount ≤
      (12 + 2 * c_tof) * (R * w) +
        2 * ((ldPar.map Gate.tof).sum + (spec.ldCopy.map Gate.tof).sum + T_c) := by
    refine le_trans (Circ.tofCount_legal_le _) ?_
    unfold jpCircAbs
    obtain ⟨htW, -, -⟩ := (jpWAbs Lξ q L w R CopyWork CopyInstr).counts (coreFeedAbs spec ldCorr)
    simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append, List.sum_append,
      List.map_reverse, List.sum_reverse, (jpWAbs Lξ q L w R CopyWork CopyInstr).tof_hY, htW]
    have hcopy : 2 * (L * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * (R * w) := by
      have h1 : 3 * (q * q) + 2 * q ≤ 3 * (q * q + (q + q)) := by omega
      have h2 : L * (3 * (q * q) + 2 * q) ≤ 3 * nEv q L := by unfold nEv; nlinarith
      nlinarith
    have e : (12 + 2 * c_tof) * (R * w) = 12 * (R * w) + 2 * (c_tof * (R * w)) := by ring
    omega
  have hlen_wc : ∀ s, (wordCorr ldCorr (cMaskAbs Lξ q L w R CopyWork CopyInstr)
      (cBitAbs Lξ q L w R CopyWork CopyInstr) (bankRegAbs Lξ q L w R CopyWork CopyInstr) s).length ≤
      2 * B_c + (R * w + R * w + 1) := by
    intro s; rw [length_wordCorr]; have := hBc s; omega
  have hop_core : (coreFeedAbs spec ldCorr).opCount ≤
      2 * (c_op * (R * w)) + 3 * (R * w + R * w) + (2 * B_c + (R * w + R * w + 1)) := by
    unfold coreFeedAbs
    simp only [Circ.opCount_seq]
    have hf := opCount_feedWith_le (parAbs Lξ q L w R CopyWork CopyInstr)
      (bankRegAbs Lξ q L w R CopyWork CopyInstr) _ (2 * B_c + (R * w + R * w + 1)) hlen_wc
    omega
  have hop_leg : (Circ.legal (jpCircAbs spec ldPar ldCorr)).opCount ≤
      (117 + 6 * c_op) * (R * w) + 6 * (ldPar.length + spec.ldCopy.length + B_c) := by
    have hraw : (jpCircAbs spec ldPar ldCorr).opCount ≤
        (39 + 2 * c_op) * (R * w) + 2 * (ldPar.length + spec.ldCopy.length + B_c) := by
      unfold jpCircAbs
      obtain ⟨-, hoW, -⟩ := (jpWAbs Lξ q L w R CopyWork CopyInstr).counts (coreFeedAbs spec ldCorr)
      simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_append, List.length_reverse,
        (jpWAbs Lξ q L w R CopyWork CopyInstr).length_hY, hoW]
      have hcopy : 2 * (L * (w + w) * (3 * (q * q) + 2 * q)) ≤ 12 * (R * w) := by
        have h1 : 3 * (q * q) + 2 * q ≤ 3 * (q * q + (q + q)) := by omega
        have h2 : L * (3 * (q * q) + 2 * q) ≤ 3 * nEv q L := by unfold nEv; nlinarith
        nlinarith
      have hhy : L * 3 * (w + w) ≤ 6 * (R * w) := by
        have h1 : L * w ≤ R * w := Nat.mul_le_mul_right w hLR
        have h2 : L * 3 * (w + w) = 6 * (L * w) := by ring
        omega
      have hfl : 2 * (6 * (q * q)) ≤ 12 * (R * w) := by
        have : q * q ≤ R * w := le_trans (by omega : q * q ≤ R) hR_le_Rw; omega
      have e : (39 + 2 * c_op) * (R * w) = 39 * (R * w) + 2 * (c_op * (R * w)) := by ring
      omega
    have h1 := Circ.opCount_legal_le (jpCircAbs spec ldPar ldCorr)
    have e : 3 * ((39 + 2 * c_op) * (R * w) + 2 * (ldPar.length + spec.ldCopy.length + B_c)) =
        (117 + 6 * c_op) * (R * w) + 6 * (ldPar.length + spec.ldCopy.length + B_c) := by ring
    omega
  have haux : auxQubitsAbs q L w R CopyWork CopyInstr ≤ (10 + c_work + c_instr) * (R * w) := by
    unfold auxQubitsAbs
    have h1 : L * ((q * q + 2 * q) * (w + w)) ≤ 2 * (R * w) := by
      have : L * ((q * q + 2 * q) * (w + w)) = 2 * (nEv q L * w) := by unfold nEv; ring
      have hnw : nEv q L * w ≤ R * w := Nat.mul_le_mul_right w hhR
      omega
    have hqRw : q * q + 2 * q ≤ R * w := le_trans hqR hR_le_Rw
    have e : (10 + c_work + c_instr) * (R * w) =
        10 * (R * w) + c_work * (R * w) + c_instr * (R * w) := by ring
    omega
  have hinstr : instrBitsAbs q w R CopyInstr ≤ (4 + c_instr) * (R * w) := by
    unfold instrBitsAbs
    have hqRw : q * q ≤ R * w := le_trans (by omega : q * q ≤ R) hR_le_Rw
    have e : (4 + c_instr) * (R * w) = 4 * (R * w) + c_instr * (R * w) := by ring
    omega
  exact ⟨hhR, RecordsAre.legal_iff.2 hrec_raw, hout, Circ.elem_legal hnoT,
    htof_leg, hop_leg, haux, hinstr⟩

end AbsCore

end AbstractCopyErase

end JointPrep

end Supply

end Graded
