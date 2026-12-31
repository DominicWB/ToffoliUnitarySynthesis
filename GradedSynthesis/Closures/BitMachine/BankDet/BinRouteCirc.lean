import GradedSynthesis.Bank.Batch
import GradedSynthesis.Semantics.Elementary
import GradedSynthesis.Closures.BitMachine.BankDet.DistGraphMath

/-!
# Standalone elementary bin-routing circuit and `PackedBank.Routed` (Lemma 6.2)

Implements the deterministic Beneš bin-routing circuit of Lemma 6.2 (Section 6.4):
for `B = 2^k` bins (`r ↦ r % B`) and word width `w`, ONE common elementary reversible gate list
`binRoutePre R h w k hh` (independent of matching label `a : Fin M`) routes both the left and
right `h`-tuples of `w`-bit source words into `R` bank registers using `O(w R)` elementary
operations and qubits (including all temporary qubit preparations) plus `O(R)` control wires
(`swL, enL, swR, enR`).

Proves:
* `(Circ.ofList pre).Elem` and `(Circ.ofList pre.reverse).Elem` (CNOT/Toffoli on distinct wires),
* exact wire count `Fintype.card (BinRtW R h w k)` and operation count `(Circ.ofList pre).opCount`,
* coherent copy, arbitrary dense bank phase `czReg (bankFhat b.m G) binBankL binBankR`, and clean
  uncomputation for every matching `a : Fin M` and matrix family `G`,
* direct bridge to `Bank.BatchW.Tests` via `binRouterOf` (`lk = fun _ => 0`) and `Bank.BatchW.ancN`,
* `PackedBank` and `PackedBank.Routed`, plus `distPackedBank_spec` combining `DistGraphMath`
  and `BinRouteCirc`. -/

open scoped BigOperators
open Matrix Finset

namespace Graded.BankDet

open Circ

/-! ### Bin positions and packed-bank structure -/

/-- The binary bin address `r mod 2^k` as a `k`-bit string. -/
def binPos (k : ℕ) (r : ℕ) : Fin k → Bool :=
  (Bank.posIdx k).symm ⟨r % 2 ^ k, Nat.mod_lt r (Nat.two_pow_pos k)⟩

/-- Initial intermediate bin address of source `j : Fin h` (assuming `h ≤ 2^k`). -/
def binSrc0 {h k : ℕ} (hh : h ≤ 2 ^ k) (j : Fin h) : Fin k → Bool :=
  (Bank.posIdx k).symm ⟨j.1, lt_of_lt_of_le j.2 hh⟩

lemma binSrc0_injective {h k : ℕ} (hh : h ≤ 2 ^ k) : Function.Injective (binSrc0 hh) := by
  intro j₁ j₂ hj
  have h1 := congrArg (Bank.posIdx k) hj
  simp only [binSrc0, Equiv.apply_symm_apply, Fin.mk.injEq] at h1
  exact Fin.ext h1

lemma binPos_injective_of_mod_injective {R h k : ℕ} {ℓ : Fin h → Fin R}
    (hmod : Function.Injective fun j => (ℓ j).1 % 2 ^ k) :
    Function.Injective fun j => binPos k (ℓ j).1 := by
  intro j₁ j₂ hj
  have h1 := congrArg (fun x => (Bank.posIdx k x).1) hj
  simp only [binPos, Equiv.apply_symm_apply] at h1
  exact hmod h1

/-- Concrete serialized data of a Lemma 6.2 packed & bin-routed bank. -/
structure PackedBank (M h : ℕ) where
  R : ℕ
  k : ℕ
  m : Fin M → Fin h → Fin R × Fin R
  swL : Fin M → Bank.SwI k → Bool
  swR : Fin M → Bank.SwI k → Bool
  enL : Fin M → Fin R → Bool
  enR : Fin M → Fin R → Bool

/-- Deterministic bin router for `Bank.BatchW.Tests`: every link of bank position `r` goes to
its bin `binPos k r`. -/
def binRouterOf (R h k : ℕ) (hh : h ≤ 2 ^ k) : Bank.Router R h where
  k := k
  nbr r _ := binPos k r.1
  hh := hh

/-- Bridge from a `PackedBank` to a `Bank.Router`. -/
def PackedBank.router {M h : ℕ} (b : PackedBank M h) (hh : h ≤ 2 ^ b.k) : Bank.Router b.R h :=
  binRouterOf b.R h b.k hh

lemma binRouterOf_tests {R M h k : ℕ} (hh : h ≤ 2 ^ k) {m : Fin M → Fin h → Fin R × Fin R}
    (hL : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hR : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k) :
    Bank.BatchW.Tests m (binRouterOf R h k hh) := by
  intro a
  exact ⟨⟨fun _ => 0, binPos_injective_of_mod_injective (hL a)⟩,
    ⟨fun _ => 0, binPos_injective_of_mod_injective (hR a)⟩⟩

/-! ### Single-side elementary bin-routing gadget (`SideRtW`, `sideRoute`) -/

/-- Wires of one side of the bin-routing circuit: `R` bank words of width `w`, `h` source words
of width `w`, `2^k` reusable intermediate bin wires, Beneš switch settings, and `R` enable flags. -/
inductive SideRtW (R h w k : ℕ)
  | bank : Fin R → Fin w → SideRtW R h w k
  | src : Fin h → Fin w → SideRtW R h w k
  | mid : (Fin k → Bool) → SideRtW R h w k
  | sw : Bank.SwI k → SideRtW R h w k
  | en : Fin R → SideRtW R h w k
  deriving DecidableEq, Fintype

/-- The Beneš switch network on the `2^k` intermediate wires (3 elementary gates per switch). -/
noncomputable def sideNetG (R h w k : ℕ) : List (Gate (SideRtW R h w k)) :=
  (Bank.net k).flatMap fun s => Bank.fred (SideRtW.sw s.1) (SideRtW.mid s.2.1) (SideRtW.mid s.2.2)

/-- Copy bit plane `b` of the `h` sources into the first `h` intermediate wires. -/
def sideCpG (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) : List (Gate (SideRtW R h w k)) :=
  (List.finRange h).map fun j => Gate.cnot (SideRtW.src j b) (SideRtW.mid (binSrc0 hh j))

/-- One Toffoli per bank position `r`, XORing `mid (r % 2^k)` into `bank r b` controlled by `en r`. -/
def sideEnT (R h w k : ℕ) (b : Fin w) :
    List (SideRtW R h w k × SideRtW R h w k × SideRtW R h w k) :=
  (List.finRange R).map fun r => (SideRtW.en r, SideRtW.mid (binPos k r.1), SideRtW.bank r b)

/-- Bit plane `b` of one-sided bin routing: copy, Beneš, enable-controlled XOR, reverse Beneš,
erase copies. -/
noncomputable def sidePlaneG (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    List (Gate (SideRtW R h w k)) :=
  sideCpG R h w k hh b ++ sideNetG R h w k ++ (sideEnT R h w k b).map tofOf ++
    (sideNetG R h w k).reverse ++ sideCpG R h w k hh b

/-- Complete one-sided bin-routing gate list over all `w` bit planes. -/
noncomputable def sideRoute (R h w k : ℕ) (hh : h ≤ 2 ^ k) : List (Gate (SideRtW R h w k)) :=
  (List.finRange w).flatMap (sidePlaneG R h w k hh)

/-! #### Elementary & classical properties and length of `sideRoute` -/

lemma sideNetG_elem (R h w k : ℕ) : ∀ g ∈ sideNetG R h w k, g.Elem := by
  intro g hg
  simp only [sideNetG, List.mem_flatMap] at hg
  obtain ⟨s, hs, hg⟩ := hg
  have hne : s.2.1 ≠ s.2.2 := Bank.net_ne k s hs
  simp only [Bank.fred, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp [Gate.Elem, hne.symm]
  · simp [Gate.Elem, hne]
  · simp [Gate.Elem, hne.symm]

lemma sideCpG_elem (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    ∀ g ∈ sideCpG R h w k hh b, g.Elem := by
  intro g hg
  simp only [sideCpG, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp [Gate.Elem]

lemma sideEnT_elem (R h w k : ℕ) (b : Fin w) :
    ∀ g ∈ (sideEnT R h w k b).map tofOf, g.Elem := by
  intro g hg
  simp only [sideEnT, List.map_map, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp [tofOf, Gate.Elem]

lemma sidePlaneG_elem (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    ∀ g ∈ sidePlaneG R h w k hh b, g.Elem := by
  intro g hg
  simp only [sidePlaneG, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact sideCpG_elem R h w k hh b g hg
  · exact sideNetG_elem R h w k g hg
  · exact sideEnT_elem R h w k b g hg
  · exact sideNetG_elem R h w k g hg
  · exact sideCpG_elem R h w k hh b g hg

lemma sideRoute_elem (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    ∀ g ∈ sideRoute R h w k hh, g.Elem := by
  intro g hg
  simp only [sideRoute, List.mem_flatMap] at hg
  obtain ⟨b, _, hg⟩ := hg
  exact sidePlaneG_elem R h w k hh b g hg

lemma sideNetG_classical (R h w k : ℕ) : ∀ g ∈ sideNetG R h w k, Classical g := by
  intro g hg
  simp only [sideNetG, List.mem_flatMap] at hg
  obtain ⟨s, _, hg⟩ := hg
  exact Bank.fred_classical _ _ _ g hg

lemma sideCpG_classical (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    ∀ g ∈ sideCpG R h w k hh b, Classical g := by
  intro g hg
  simp only [sideCpG, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  trivial

lemma sidePlaneG_classical (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    ∀ g ∈ sidePlaneG R h w k hh b, Classical g := by
  intro g hg
  simp only [sidePlaneG, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact sideCpG_classical R h w k hh b g hg
  · exact sideNetG_classical R h w k g hg
  · exact xorLayer_classical _ g hg
  · exact sideNetG_classical R h w k g hg
  · exact sideCpG_classical R h w k hh b g hg

lemma sideRoute_classical (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    ∀ g ∈ sideRoute R h w k hh, Classical g := by
  intro g hg
  simp only [sideRoute, List.mem_flatMap] at hg
  obtain ⟨b, _, hg⟩ := hg
  exact sidePlaneG_classical R h w k hh b g hg

lemma sideNetG_length (R h w k : ℕ) : (sideNetG R h w k).length = 3 * (k * 2 ^ k) := by
  unfold sideNetG
  rw [← Bank.length_net k]
  generalize Bank.net k = L
  induction L with
  | nil => simp
  | cons s L ih => simp [List.flatMap_cons, Bank.fred, ih]; ring

lemma sidePlaneG_length (R h w k : ℕ) (hh : h ≤ 2 ^ k) (b : Fin w) :
    (sidePlaneG R h w k hh b).length = 2 * h + 6 * (k * 2 ^ k) + R := by
  simp only [sidePlaneG, List.length_append, List.length_reverse, sideNetG_length, sideCpG,
    sideEnT, List.length_map, List.length_finRange]
  ring

lemma sideRoute_length (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    (sideRoute R h w k hh).length = w * (2 * h + 6 * (k * 2 ^ k) + R) := by
  unfold sideRoute
  have hgen : ∀ (l : List (Fin w)),
      (l.flatMap (sidePlaneG R h w k hh)).length = l.length * (2 * h + 6 * (k * 2 ^ k) + R) := by
    intro l
    induction l with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, sidePlaneG_length, ih, List.length_cons]
      ring
  rw [hgen, List.length_finRange]

/-! #### Semantics of `sideRoute` -/

/-- Intermediate wires start clean (`false`). -/
def SideClean {R h w k : ℕ} (z : Bits (SideRtW R h w k)) : Prop :=
  ∀ p, z (SideRtW.mid p) = false

/-- Intermediate contents after copying bit plane `b`. -/
noncomputable def sideCpv {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (SideRtW R h w k))
    (b : Fin w) : (Fin k → Bool) → Bool :=
  Function.extend (binSrc0 hh) (fun j => z (SideRtW.src j b)) (fun _ => false)

/-- Intermediate contents after the Beneš network. -/
noncomputable def sideMidAfter {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (SideRtW R h w k))
    (b : Fin w) : (Fin k → Bool) → Bool :=
  Bank.runSw (fun s => z (SideRtW.sw s)) (Bank.net k) (sideCpv hh z b)

/-- Bit XORed into bank bit `(r, b)`. -/
noncomputable def sideLinkVal {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (SideRtW R h w k))
    (r : Fin R) (b : Fin w) : Bool :=
  z (SideRtW.en r) && sideMidAfter hh z b (binPos k r.1)

/-- Basis map of `sidePlaneG b`. -/
noncomputable def sidePlaneFn {R h w k : ℕ} (hh : h ≤ 2 ^ k) (b : Fin w)
    (z : Bits (SideRtW R h w k)) : Bits (SideRtW R h w k)
  | SideRtW.bank r b' =>
      if b' = b then xor (z (SideRtW.bank r b)) (sideLinkVal hh z r b) else z (SideRtW.bank r b')
  | u => z u

/-- Basis map of `sideRoute`: only the bank changes. -/
noncomputable def sideRouteFn {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (SideRtW R h w k)) :
    Bits (SideRtW R h w k)
  | SideRtW.bank r b => xor (z (SideRtW.bank r b)) (sideLinkVal hh z r b)
  | u => z u

private lemma listFn_sideSwitches {R h w k : ℕ}
    (L : List (Bank.SwI k × (Fin k → Bool) × (Fin k → Bool)))
    (hL : ∀ s ∈ L, s.2.1 ≠ s.2.2) (z : Bits (SideRtW R h w k)) :
    listFn (L.flatMap fun s => Bank.fred (SideRtW.sw s.1) (SideRtW.mid s.2.1) (SideRtW.mid s.2.2)) z =
      Function.extend SideRtW.mid
        (Bank.runSw (fun s => z (SideRtW.sw s)) L (fun p => z (SideRtW.mid p))) z := by
  have hinj : Function.Injective (SideRtW.mid : (Fin k → Bool) → SideRtW R h w k) := by
    intro p p' hp; cases hp; rfl
  induction L generalizing z with
  | nil =>
    funext u
    simp only [List.flatMap_nil, listFn_nil, id, Bank.runSw_nil]
    by_cases hu : ∃ p, SideRtW.mid p = u
    · obtain ⟨p, rfl⟩ := hu
      rw [hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hu]
  | cons s L ih =>
    rw [List.flatMap_cons, listFn_append, Function.comp_apply,
      Bank.listFn_fred _ _ _ (by simp) (by simp) (by simpa using hL s List.mem_cons_self)]
    rw [ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')), Bank.runSw_cons]
    funext u
    split_ifs with hc
    · have hsw : (fun s' => (z ∘ Equiv.swap (SideRtW.mid s.2.1) (SideRtW.mid s.2.2))
          (SideRtW.sw s')) = fun s' => z (SideRtW.sw s') := by
        funext s'
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      have hmid : (fun p => (z ∘ Equiv.swap (SideRtW.mid s.2.1) (SideRtW.mid s.2.2))
          (SideRtW.mid p)) = (fun p => z (SideRtW.mid p)) ∘ Equiv.swap s.2.1 s.2.2 := by
        funext p
        simp only [Function.comp_apply]
        rw [hinj.swap_apply]
      simp only [hc, if_true] at *
      rw [hsw, hmid]
      by_cases hu : ∃ p, SideRtW.mid p = u
      · obtain ⟨p, rfl⟩ := hu
        rw [hinj.extend_apply, hinj.extend_apply]
      · rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun hp => hu ⟨_, hp.symm⟩) (fun hp => hu ⟨_, hp.symm⟩)]
    · simp only [hc] at *

private lemma listFn_sideNetG {R h w k : ℕ} (z : Bits (SideRtW R h w k)) :
    listFn (sideNetG R h w k) z =
      Function.extend SideRtW.mid
        (Bank.runSw (fun s => z (SideRtW.sw s)) (Bank.net k) (fun p => z (SideRtW.mid p))) z :=
  listFn_sideSwitches (Bank.net k) (Bank.net_ne k) z

private lemma sideNetG_apply_of_not_mid {R h w k : ℕ} (z : Bits (SideRtW R h w k))
    (u : SideRtW R h w k) (hu : ∀ p, SideRtW.mid p ≠ u) :
    listFn (sideNetG R h w k) z u = z u := by
  rw [listFn_sideNetG, Function.extend_apply' _ _ _ (fun ⟨p, hp⟩ => hu p hp)]

private lemma sideNetG_apply_mid {R h w k : ℕ} (z : Bits (SideRtW R h w k)) (p : Fin k → Bool) :
    listFn (sideNetG R h w k) z (SideRtW.mid p) =
      Bank.runSw (fun s => z (SideRtW.sw s)) (Bank.net k) (fun p => z (SideRtW.mid p)) p := by
  rw [listFn_sideNetG]
  exact Function.Injective.extend_apply (fun p₁ p₂ hp => by cases hp; rfl) _ _ _

private lemma sideCpG_apply_mid {R h w k : ℕ} (hh : h ≤ 2 ^ k) (b : Fin w)
    (z : Bits (SideRtW R h w k)) (p : Fin k → Bool) :
    listFn (sideCpG R h w k hh b) z (SideRtW.mid p) = xor (z (SideRtW.mid p)) (sideCpv hh z b p) := by
  have hcnot : sideCpG R h w k hh b = ((List.finRange h).map fun j =>
      ((SideRtW.src j b : SideRtW R h w k), (SideRtW.mid (binSrc0 hh j) : SideRtW R h w k))).map
        fun g => Gate.cnot g.1 g.2 := by
    rw [sideCpG, List.map_map]; rfl
  rw [hcnot, Bank.listFn_cnotLayer _ (by simp)]
  congr 1
  by_cases hp : ∃ j, binSrc0 hh j = p
  · obtain ⟨j, rfl⟩ := hp
    rw [sideCpv, (binSrc0_injective hh).extend_apply,
      Bank.cnotVal_map_inj (t := fun j => (SideRtW.mid (binSrc0 hh j) : SideRtW R h w k)) _
        (List.nodup_finRange h) _ (fun j₁ j₂ hj => binSrc0_injective hh (SideRtW.mid.inj hj))
        z j (List.mem_finRange j)]
  · rw [sideCpv, Function.extend_apply' _ _ _ hp]
    exact Bank.cnotVal_map_of_not_mem _ _ _ z _ (fun j _ hj => hp ⟨j, SideRtW.mid.inj hj⟩)

private lemma sideCpG_apply_of_not_mid {R h w k : ℕ} (hh : h ≤ 2 ^ k) (b : Fin w)
    (z : Bits (SideRtW R h w k)) (u : SideRtW R h w k) (hu : ∀ p, SideRtW.mid p ≠ u) :
    listFn (sideCpG R h w k hh b) z u = z u := by
  have hcnot : sideCpG R h w k hh b = ((List.finRange h).map fun j =>
      ((SideRtW.src j b : SideRtW R h w k), (SideRtW.mid (binSrc0 hh j) : SideRtW R h w k))).map
        fun g => Gate.cnot g.1 g.2 := by
    rw [sideCpG, List.map_map]; rfl
  rw [hcnot, Bank.listFn_cnotLayer _ (by simp),
    Bank.cnotVal_map_of_not_mem _ _ _ z _ (fun j _ => hu _), Bool.xor_false]

private lemma sideEnT_ctrl (R h w k : ℕ) (b : Fin w) :
    ∀ g ∈ sideEnT R h w k b, ∀ g' ∈ sideEnT R h w k b, g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
  intro g hg g' hg'
  simp only [sideEnT, List.mem_map] at hg hg'
  obtain ⟨_, _, rfl⟩ := hg
  obtain ⟨_, _, rfl⟩ := hg'
  simp

private lemma sideEnT_apply_bank {R h w k : ℕ} (b : Fin w) (z : Bits (SideRtW R h w k))
    (r : Fin R) :
    listFn ((sideEnT R h w k b).map tofOf) z (SideRtW.bank r b) =
      xor (z (SideRtW.bank r b)) (z (SideRtW.en r) && z (SideRtW.mid (binPos k r.1))) := by
  rw [listFn_xorLayer _ (sideEnT_ctrl R h w k b)]
  congr 1
  have hfm : sideEnT R h w k b = (List.finRange R).flatMap fun r' =>
      [(SideRtW.en r', SideRtW.mid (binPos k r'.1), SideRtW.bank r' b)] := by
    simp [sideEnT, List.flatMap_eq_foldl]
    induction (List.finRange R) with
    | nil => simp
    | cons x xs ih => simp [ih]
  rw [hfm, Bank.xorVal_flatMap _ (List.nodup_finRange R) _ z _ r (List.mem_finRange r)]
  · simp [xorVal]
  · intro r' _ hne g hg
    simp only [List.mem_singleton] at hg
    subst hg
    simp [hne]

private lemma sideEnT_apply_of_ne {R h w k : ℕ} (b : Fin w) (z : Bits (SideRtW R h w k))
    (u : SideRtW R h w k) (hu : ∀ r, SideRtW.bank r b ≠ u) :
    listFn ((sideEnT R h w k b).map tofOf) z u = z u := by
  rw [listFn_xorLayer _ (sideEnT_ctrl R h w k b), Bank.xorVal_of_not_mem, Bool.xor_false]
  intro g hg
  simp only [sideEnT, List.mem_map] at hg
  obtain ⟨r, _, rfl⟩ := hg
  exact hu r

private lemma sideCpv_congr {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z z' : Bits (SideRtW R h w k))
    (b : Fin w) (hs : ∀ j, z (SideRtW.src j b) = z' (SideRtW.src j b)) :
    sideCpv hh z b = sideCpv hh z' b := by
  unfold sideCpv; congr 1; funext j; exact hs j

private lemma sideLinkVal_congr {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z z' : Bits (SideRtW R h w k))
    (b : Fin w) (hs : ∀ j, z (SideRtW.src j b) = z' (SideRtW.src j b))
    (hsw : ∀ s, z (SideRtW.sw s) = z' (SideRtW.sw s))
    (he : ∀ r, z (SideRtW.en r) = z' (SideRtW.en r)) (r : Fin R) :
    sideLinkVal hh z r b = sideLinkVal hh z' r b := by
  have hm : sideMidAfter hh z b = sideMidAfter hh z' b := by
    unfold sideMidAfter
    rw [sideCpv_congr hh z z' b hs]
    congr 1; funext s; exact hsw s
  simp only [sideLinkVal, hm, he]

private theorem listFn_sidePlaneG {R h w k : ℕ} (hh : h ≤ 2 ^ k) (b : Fin w)
    (z : Bits (SideRtW R h w k)) (hz : SideClean z) :
    listFn (sidePlaneG R h w k hh b) z = sidePlaneFn hh b z := by
  have hmidinj : Function.Injective (SideRtW.mid : (Fin k → Bool) → SideRtW R h w k) := by
    intro p₁ p₂ hp; cases hp; rfl
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = listFn (sideCpG R h w k hh b) z := ⟨_, rfl⟩
  have e1m : ∀ p, z₁ (SideRtW.mid p) = sideCpv hh z b p := by
    intro p; rw [hz₁, sideCpG_apply_mid, hz p, Bool.false_xor]
  have e1o : ∀ u, (∀ p, SideRtW.mid p ≠ u) → z₁ u = z u := by
    intro u hu; rw [hz₁, sideCpG_apply_of_not_mid _ _ _ _ hu]
  obtain ⟨z₂, hz₂⟩ : ∃ z₂, z₂ = listFn (sideNetG R h w k) z₁ := ⟨_, rfl⟩
  have hsw₁ : (fun s => z₁ (SideRtW.sw s)) = fun s => z (SideRtW.sw s) := by
    funext s; exact e1o _ (fun p => by simp)
  have e2m : ∀ p, z₂ (SideRtW.mid p) = sideMidAfter hh z b p := by
    intro p
    rw [hz₂, sideNetG_apply_mid, hsw₁, sideMidAfter]
    congr 1; funext p'; exact e1m p'
  have e2o : ∀ u, (∀ p, SideRtW.mid p ≠ u) → z₂ u = z₁ u := by
    intro u hu; rw [hz₂, sideNetG_apply_of_not_mid _ _ hu]
  obtain ⟨z₃, hz₃⟩ : ∃ z₃, z₃ = listFn ((sideEnT R h w k b).map tofOf) z₂ := ⟨_, rfl⟩
  have e3b : ∀ r, z₃ (SideRtW.bank r b) = xor (z (SideRtW.bank r b)) (sideLinkVal hh z r b) := by
    intro r
    rw [hz₃, sideEnT_apply_bank, e2m, e2o _ (fun p => by simp), e2o _ (fun p => by simp),
      e1o _ (fun p => by simp), e1o _ (fun p => by simp)]
    rfl
  have e3o : ∀ u, (∀ r, SideRtW.bank r b ≠ u) → z₃ u = z₂ u := by
    intro u hu; rw [hz₃, sideEnT_apply_of_ne _ _ _ hu]
  let y : Bits (SideRtW R h w k) := fun u => if ∃ r, SideRtW.bank r b = u then z₃ u else z₁ u
  have hy : listFn (sideNetG R h w k) y = z₃ := by
    have hswy : (fun s => y (SideRtW.sw s)) = fun s => z (SideRtW.sw s) := by
      funext s; simp only [y]; rw [if_neg (by simp), e1o _ (fun p => by simp)]
    have hmy : (fun p => y (SideRtW.mid p)) = sideCpv hh z b := by
      funext p; simp only [y]; rw [if_neg (by simp), e1m]
    rw [listFn_sideNetG, hswy, hmy]
    funext u
    by_cases hu : ∃ p, SideRtW.mid p = u
    · obtain ⟨p, rfl⟩ := hu
      rw [hmidinj.extend_apply, e3o _ (fun r => by simp), e2m]; rfl
    · rw [Function.extend_apply' _ _ _ hu]
      simp only [y]
      split_ifs with hb
      · rfl
      · push Not at hu hb
        rw [e3o _ hb, e2o _ hu]
  obtain ⟨z₄, hz₄⟩ : ∃ z₄, z₄ = listFn (sideNetG R h w k).reverse z₃ := ⟨_, rfl⟩
  have e4 : z₄ = y := by rw [hz₄, ← hy, listFn_reverse_apply]
  have hfin : listFn (sideCpG R h w k hh b) y = sidePlaneFn hh b z := by
    funext u
    cases u with
    | mid p =>
      rw [sideCpG_apply_mid]
      simp only [y]
      rw [if_neg (by simp), e1m]
      have : sideCpv hh y b = sideCpv hh z b := by
        apply sideCpv_congr
        intro j; simp only [y]; rw [if_neg (by simp), e1o _ (fun p => by simp)]
      rw [this, Bool.xor_self]
      exact (hz p).symm
    | bank r b' =>
      rw [sideCpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, sidePlaneFn]
      by_cases hb : b' = b
      · subst hb; rw [if_pos ⟨r, rfl⟩, if_pos rfl, e3b]
      · rw [if_neg (by simp [Ne.symm hb]), if_neg hb, e1o _ (fun p => by simp)]
    | src j b' =>
      rw [sideCpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, sidePlaneFn]; rw [if_neg (by simp), e1o _ (fun p => by simp)]
    | sw s =>
      rw [sideCpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, sidePlaneFn]; rw [if_neg (by simp), e1o _ (fun p => by simp)]
    | en r =>
      rw [sideCpG_apply_of_not_mid _ _ _ _ (fun p => by simp)]
      simp only [y, sidePlaneFn]; rw [if_neg (by simp), e1o _ (fun p => by simp)]
  rw [sidePlaneG, listFn_append, listFn_append, listFn_append, listFn_append]
  simp only [Function.comp_apply]
  rw [← hz₁, ← hz₂, ← hz₃, ← hz₄, e4, hfin]

private noncomputable def sideRouteOn {R h w k : ℕ} (hh : h ≤ 2 ^ k) (l : List (Fin w))
    (z : Bits (SideRtW R h w k)) : Bits (SideRtW R h w k)
  | SideRtW.bank r b =>
      if b ∈ l then xor (z (SideRtW.bank r b)) (sideLinkVal hh z r b) else z (SideRtW.bank r b)
  | u => z u

private lemma listFn_sidePlanes {R h w k : ℕ} (hh : h ≤ 2 ^ k) :
    ∀ (l : List (Fin w)), l.Nodup → ∀ z : Bits (SideRtW R h w k), SideClean z →
      listFn (l.flatMap (sidePlaneG R h w k hh)) z = sideRouteOn hh l z
  | [], _, z, _ => by funext u; cases u <;> simp [sideRouteOn]
  | b :: l, hnd, z, hz => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, listFn_append, Function.comp_apply, listFn_sidePlaneG hh b z hz,
      listFn_sidePlanes hh l hnd.2 (sidePlaneFn hh b z) (fun p => hz p)]
    funext u
    cases u with
    | bank r b' =>
      simp only [sideRouteOn, sidePlaneFn, List.mem_cons]
      have hlv : sideLinkVal hh (sidePlaneFn hh b z) r b' = sideLinkVal hh z r b' :=
        sideLinkVal_congr hh _ _ b' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) r
      by_cases hb : b' = b
      · subst hb; rw [if_neg hnd.1, if_pos rfl, if_pos (Or.inl rfl)]
      · rw [if_neg hb, hlv]
        by_cases hl : b' ∈ l
        · rw [if_pos hl, if_pos (Or.inr hl)]
        · rw [if_neg hl, if_neg (by simp [hb, hl])]
    | src j b' => rfl
    | mid p => rfl
    | sw s => rfl
    | en r => rfl

/-- On states with clean intermediate wires, `sideRoute` acts as `sideRouteFn`. -/
theorem actsAs_sideRoute (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    ActsAs (sideRoute R h w k hh) SideClean (sideRouteFn hh) := by
  apply ActsAs.of_classical (sideRoute_classical R h w k hh)
  intro z hz
  rw [sideRoute, listFn_sidePlanes hh _ (List.nodup_finRange w) z hz]
  funext u
  cases u <;> simp [sideRouteOn, sideRouteFn]

/-- With switch settings realising a permutation `σ` extending `binSrc0 j ↦ binPos (ℓ j)` and
enable flags `en r = [∃ j, ℓ j = r]`, `sideRouteFn` scatters `src j b` into `bank (ℓ j) b`. -/
theorem sideRouteFn_bank_of_set {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (SideRtW R h w k))
    (ℓ : Fin h → Fin R) (hℓ : Function.Injective ℓ)
    (σ : Equiv.Perm (Fin k → Bool)) (hσ : ∀ j, σ (binSrc0 hh j) = binPos k (ℓ j).1)
    (hsw : ∀ u : (Fin k → Bool) → Bool,
      Bank.runSw (fun s => z (SideRtW.sw s)) (Bank.net k) u = u ∘ σ.symm)
    (hen : ∀ r, z (SideRtW.en r) = decide (∃ j, ℓ j = r))
    (r : Fin R) (b : Fin w) :
    bv (sideRouteFn hh z (SideRtW.bank r b)) =
      bv (z (SideRtW.bank r b)) + ∑ j : Fin h, if ℓ j = r then bv (z (SideRtW.src j b)) else 0 := by
  simp only [sideRouteFn]
  rw [bv_xor]
  congr 1
  by_cases hr : ∃ j, ℓ j = r
  · obtain ⟨j, rfl⟩ := hr
    have hsum : (∑ j' : Fin h, if ℓ j' = ℓ j then bv (z (SideRtW.src j' b)) else 0) =
        bv (z (SideRtW.src j b)) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro j' _ hj'; rw [if_neg (fun e => hj' (hℓ e))]
      · simp
    rw [hsum]
    have hen1 : z (SideRtW.en (ℓ j)) = true := by rw [hen]; exact decide_eq_true ⟨j, rfl⟩
    have hmid : sideMidAfter hh z b (binPos k (ℓ j).1) = z (SideRtW.src j b) := by
      unfold sideMidAfter
      rw [hsw, Function.comp_apply, ← hσ j, Equiv.symm_apply_apply, sideCpv,
        (binSrc0_injective hh).extend_apply]
    simp [sideLinkVal, hen1, hmid]
  · have hen0 : z (SideRtW.en r) = false := by rw [hen]; exact decide_eq_false hr
    have hsum : (∑ j : Fin h, if ℓ j = r then bv (z (SideRtW.src j b)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun e => hr ⟨j, e⟩
    rw [hsum]
    simp [sideLinkVal, hen0]

/-! ### Two-sided bin-routing circuit (`BinRtW`, `binRoutePre`, `PackedBank.Routed`) -/

/-- Wires of the two-sided bin-routing circuit: left/right sources, left/right banks, one shared
`2^k`-qubit intermediate register, and left/right Beneš switch & enable control wires. -/
inductive BinRtW (R h w k : ℕ)
  | srcL : Fin h → Fin w → BinRtW R h w k
  | srcR : Fin h → Fin w → BinRtW R h w k
  | bankL : Fin R → Fin w → BinRtW R h w k
  | bankR : Fin R → Fin w → BinRtW R h w k
  | mid : (Fin k → Bool) → BinRtW R h w k
  | swL : Bank.SwI k → BinRtW R h w k
  | swR : Bank.SwI k → BinRtW R h w k
  | enL : Fin R → BinRtW R h w k
  | enR : Fin R → BinRtW R h w k
  deriving DecidableEq, Fintype

/-- Exact qubit count of `BinRtW R h w k`. -/
lemma card_BinRtW (R h w k : ℕ) :
    Fintype.card (BinRtW R h w k) =
      2 * (h * w) + 2 * (R * w) + 2 ^ k + 2 * (k * 2 ^ k) + 2 * R := by
  let e : BinRtW R h w k ≃
      (Fin h × Fin w) ⊕ (Fin h × Fin w) ⊕ (Fin R × Fin w) ⊕ (Fin R × Fin w) ⊕
      (Fin k → Bool) ⊕ Bank.SwI k ⊕ Bank.SwI k ⊕ Fin R ⊕ Fin R :=
    { toFun
        | .srcL j b => Sum.inl (j, b)
        | .srcR j b => Sum.inr (Sum.inl (j, b))
        | .bankL r b => Sum.inr (Sum.inr (Sum.inl (r, b)))
        | .bankR r b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))
        | .mid p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
        | .swL s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))))
        | .swR s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))))
        | .enL r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))))
        | .enR r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))))
      invFun
        | Sum.inl (j, b) => .srcL j b
        | Sum.inr (Sum.inl (j, b)) => .srcR j b
        | Sum.inr (Sum.inr (Sum.inl (r, b))) => .bankL r b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))) => .bankR r b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .mid p
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s))))) => .swL s
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))))) => .swR s
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))))) => .enL r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r))))))) => .enR r
      left_inv := fun u => by cases u <;> rfl
      right_inv := fun u => by
        rcases u with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ | _ | _ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Bank.card_SwI]
  ring

/-- Left source word `j`. -/
def binSrcL (R h w k : ℕ) (j : Fin h) : Fin w → BinRtW R h w k := fun b => BinRtW.srcL j b

/-- Right source word `j`. -/
def binSrcR (R h w k : ℕ) (j : Fin h) : Fin w → BinRtW R h w k := fun b => BinRtW.srcR j b

/-- Flattened left bank register (`R * w` wires, word-major). -/
def binBankL (R h w k : ℕ) : Fin (R * w) → BinRtW R h w k :=
  fun p => BinRtW.bankL (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Flattened right bank register (`R * w` wires, word-major). -/
def binBankR (R h w k : ℕ) : Fin (R * w) → BinRtW R h w k :=
  fun p => BinRtW.bankR (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Dense bank matrix `F̂ ∈ 𝔽₂^{(Rw)×(Rw)}` placing `G a j` in block `m a j`. -/
def bankFhat0 {R M h w : ℕ} (m : Fin M → Fin h → Fin R × Fin R)
    (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Matrix (Fin R × Fin w) (Fin R × Fin w) (ZMod 2) :=
  fun p p' => ∑ a : Fin M, ∑ j : Fin h, if m a j = (p.1, p'.1) then G a j p.2 p'.2 else 0

/-- Flattened dense bank matrix on `Fin (R * w)`. -/
def bankFhat {R M h w : ℕ} (m : Fin M → Fin h → Fin R × Fin R)
    (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Matrix (Fin (R * w)) (Fin (R * w)) (ZMod 2) :=
  fun p p' => bankFhat0 m G (finProdFinEquiv.symm p) (finProdFinEquiv.symm p')

/-- Embedding of the left routing gadget into `BinRtW`. -/
def embBinL {R h w k : ℕ} : SideRtW R h w k → BinRtW R h w k
  | .bank r b => .bankL r b
  | .src j b => .srcL j b
  | .mid p => .mid p
  | .sw s => .swL s
  | .en r => .enL r

/-- Embedding of the right routing gadget into `BinRtW`. -/
def embBinR {R h w k : ℕ} : SideRtW R h w k → BinRtW R h w k
  | .bank r b => .bankR r b
  | .src j b => .srcR j b
  | .mid p => .mid p
  | .sw s => .swR s
  | .en r => .enR r

lemma embBinL_injective {R h w k : ℕ} : Function.Injective (embBinL (R := R) (h := h) (w := w) (k := k)) := by
  intro u v huv; cases u <;> cases v <;> simp_all [embBinL]

lemma embBinR_injective {R h w k : ℕ} : Function.Injective (embBinR (R := R) (h := h) (w := w) (k := k)) := by
  intro u v huv; cases u <;> cases v <;> simp_all [embBinR]

/-- ONE common elementary reversible bin-routing preparation circuit (independent of matching `a`):
left scatter followed by right scatter (sharing the `2^k` intermediate wires). -/
noncomputable def binRoutePre (R h w k : ℕ) (hh : h ≤ 2 ^ k) : List (Gate (BinRtW R h w k)) :=
  (sideRoute R h w k hh).map (Gate.map embBinL) ++ (sideRoute R h w k hh).map (Gate.map embBinR)

lemma binRoutePre_elem (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    (Circ.ofList (binRoutePre R h w k hh)).Elem := by
  apply elem_ofList
  intro g hg
  simp only [binRoutePre, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · exact (sideRoute_elem R h w k hh g' hg').map embBinL_injective
  · exact (sideRoute_elem R h w k hh g' hg').map embBinR_injective

lemma binRoutePre_reverse_elem (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    (Circ.ofList (binRoutePre R h w k hh).reverse).Elem := by
  apply elem_ofList
  intro g hg
  rw [List.mem_reverse] at hg
  simp only [binRoutePre, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · exact (sideRoute_elem R h w k hh g' hg').map embBinL_injective
  · exact (sideRoute_elem R h w k hh g' hg').map embBinR_injective

lemma binRoutePre_opCount (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    (Circ.ofList (binRoutePre R h w k hh)).opCount =
      2 * (w * (2 * h + 6 * (k * 2 ^ k) + R)) := by
  rw [opCount_ofList, binRoutePre, List.length_append, List.length_map, List.length_map,
    sideRoute_length]
  ring

lemma binRoutePre_reverse_mul (R h w k : ℕ) (hh : h ≤ 2 ^ k) :
    listOp (binRoutePre R h w k hh).reverse * listOp (binRoutePre R h w k hh) = 1 := by
  apply listOp_reverse_mul_self
  intro g hg
  simp only [binRoutePre, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · rw [Gate.isInvol_map]; exact Gate.isInvol_of_classical (sideRoute_classical R h w k hh g' hg')
  · rw [Gate.isInvol_map]; exact Gate.isInvol_of_classical (sideRoute_classical R h w k hh g' hg')

/-! #### Exact phase identity for `binRoutePre` -/

/-- Basis state with clean left/right banks and intermediate wires, and matching `a`'s control
settings loaded. -/
def BinRtGood {M h w : ℕ} (b : PackedBank M h) (a : Fin M)
    (z : Bits (BinRtW b.R h w b.k)) : Prop :=
  (∀ r i, z (BinRtW.bankL r i) = false) ∧
  (∀ r i, z (BinRtW.bankR r i) = false) ∧
  (∀ p, z (BinRtW.mid p) = false) ∧
  (∀ s, z (BinRtW.swL s) = b.swL a s) ∧
  (∀ s, z (BinRtW.swR s) = b.swR a s) ∧
  (∀ r, z (BinRtW.enL r) = b.enL a r) ∧
  (∀ r, z (BinRtW.enR r) = b.enR a r)

/-- Operator `E` is supported on basis states satisfying `BinRtGood b a`. -/
def BinRtCleanWith {M h w : ℕ} (b : PackedBank M h) (a : Fin M)
    {κ : Type*} (E : Matrix (Bits (BinRtW b.R h w b.k)) κ ℂ) : Prop :=
  ∀ z x, E z x ≠ 0 → BinRtGood b a z

private lemma bankFhat0_cross {R M h w : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2))
    (a : Fin M) (j j' : Fin h) (i i' : Fin w) :
    bankFhat0 m G ((m a j).1, i) ((m a j').2, i') = if j = j' then G a j i i' else 0 := by
  unfold bankFhat0
  have key : ∀ a' j'', m a' j'' = ((m a j).1, (m a j').2) ↔ (j = j' ∧ a' = a ∧ j'' = j) := by
    intro a' j''
    constructor
    · intro he
      by_cases hjj : j = j'
      · subst hjj
        have h1 : m a' j'' = m a j := by rw [he]
        have ha' : a' = a := hm.disjoint a' j'' a j h1
        subst ha'
        exact ⟨rfl, rfl, hm.left_inj a' (congrArg Prod.fst h1)⟩
      · exact absurd he (hm.induced a j j' a' j'' hjj)
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp only [key]
  by_cases hjj : j = j'
  · subst hjj
    rw [if_pos rfl]
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero
      (fun j'' _ => if_neg (fun h' => ha' h'.2.1))) (fun h' => absurd (Finset.mem_univ _) h')]
    rw [Finset.sum_eq_single j (fun j'' _ hj'' => if_neg (fun h' => hj'' h'.2.2))
      (fun h' => absurd (Finset.mem_univ _) h')]
    rw [if_pos ⟨rfl, rfl, rfl⟩]
  · rw [if_neg hjj]
    apply Finset.sum_eq_zero; intro a' _
    apply Finset.sum_eq_zero; intro j'' _
    exact if_neg (fun h' => hjj h'.1)

private lemma bankFhat0_phase {R M h w : ℕ} {m : Fin M → Fin h → Fin R × Fin R}
    (hm : Bank.IsBank m) (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2))
    (a : Fin M) (L Rb : Fin R × Fin w → ZMod 2) (α β : Fin h → Fin w → ZMod 2)
    (hL : ∀ p, L p = ∑ j : Fin h, if (m a j).1 = p.1 then α j p.2 else 0)
    (hR : ∀ p, Rb p = ∑ j : Fin h, if (m a j).2 = p.1 then β j p.2 else 0) :
    ∑ p, ∑ p', bankFhat0 m G p p' * L p * Rb p' =
      ∑ j : Fin h, ∑ i : Fin w, ∑ i' : Fin w, G a j i i' * α j i * β j i' := by
  have e1 : ∀ p p', bankFhat0 m G p p' * L p * Rb p' =
      ∑ j : Fin h, ∑ j' : Fin h, if (m a j).1 = p.1 then (if (m a j').2 = p'.1 then
        bankFhat0 m G p p' * α j p.2 * β j' p'.2 else 0) else 0 := by
    intro p p'
    rw [hL, hR, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j' _
    split_ifs <;> ring
  simp only [e1]
  rw [Bank.BatchW.sum_comm4]
  apply Finset.sum_congr rfl; intro j _
  have e2 : ∀ j' : Fin h, ∑ p : Fin R × Fin w, ∑ p' : Fin R × Fin w,
      (if (m a j).1 = p.1 then (if (m a j').2 = p'.1 then
        bankFhat0 m G p p' * α j p.2 * β j' p'.2 else 0) else 0) =
      ∑ i : Fin w, ∑ i' : Fin w, (if j = j' then G a j i i' else 0) * α j i * β j' i' := by
    intro j'
    have hirr : ∀ p : Fin R × Fin w, ∑ p' : Fin R × Fin w,
        (if (m a j).1 = p.1 then (if (m a j').2 = p'.1 then
          bankFhat0 m G p p' * α j p.2 * β j' p'.2 else 0) else 0) =
        if (m a j).1 = p.1 then ∑ p' : Fin R × Fin w, (if (m a j').2 = p'.1 then
          bankFhat0 m G p p' * α j p.2 * β j' p'.2 else 0) else 0 := by
      intro p; rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [hirr]
    rw [Bank.BatchW.sum_prod_ite_fst]
    apply Finset.sum_congr rfl; intro i _
    rw [Bank.BatchW.sum_prod_ite_fst]
    apply Finset.sum_congr rfl; intro i' _
    rw [bankFhat0_cross hm G a j j' i i']
  simp only [e2]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro i' _
    rw [if_neg (Ne.symm hj')]; ring
  · simp

private noncomputable def binRtLFn {R h w k : ℕ} (hh : h ≤ 2 ^ k)
    (z : Bits (BinRtW R h w k)) : Bits (BinRtW R h w k) :=
  Function.extend embBinL (sideRouteFn hh (z ∘ embBinL)) z

private noncomputable def binRtRFn {R h w k : ℕ} (hh : h ≤ 2 ^ k)
    (z : Bits (BinRtW R h w k)) : Bits (BinRtW R h w k) :=
  Function.extend embBinR (sideRouteFn hh (z ∘ embBinR)) z

private lemma binRtLFn_of_ne {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (BinRtW R h w k))
    (u : BinRtW R h w k) (hu : ∀ r i, BinRtW.bankL r i ≠ u) :
    binRtLFn hh z u = z u := by
  by_cases hex : ∃ x, embBinL x = u
  · obtain ⟨x, rfl⟩ := hex
    rw [binRtLFn, embBinL_injective.extend_apply]
    cases x with
    | bank r i => exact absurd rfl (hu r i)
    | src j i => rfl
    | mid p => rfl
    | sw s => rfl
    | en r => rfl
  · rw [binRtLFn, Function.extend_apply' _ _ _ hex]

private lemma binRtRFn_of_ne {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (BinRtW R h w k))
    (u : BinRtW R h w k) (hu : ∀ r i, BinRtW.bankR r i ≠ u) :
    binRtRFn hh z u = z u := by
  by_cases hex : ∃ x, embBinR x = u
  · obtain ⟨x, rfl⟩ := hex
    rw [binRtRFn, embBinR_injective.extend_apply]
    cases x with
    | bank r i => exact absurd rfl (hu r i)
    | src j i => rfl
    | mid p => rfl
    | sw s => rfl
    | en r => rfl
  · rw [binRtRFn, Function.extend_apply' _ _ _ hex]

/-- **Coherent copy, dense bank phase, and clean uncomputation** for `binRoutePre`, given any
switch settings realising left/right bin permutations and matching enable flags. -/
theorem binRoutePre_phase {M h w : ℕ} (b : PackedBank M h) (hm : Bank.IsBank b.m)
    (hh : h ≤ 2 ^ b.k) (a : Fin M)
    (σL : Equiv.Perm (Fin b.k → Bool))
    (hσL : ∀ j : Fin h, σL (binSrc0 hh j) = binPos b.k (b.m a j).1.1)
    (hswL : ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swL a) (Bank.net b.k) u = u ∘ σL.symm)
    (henL : ∀ r : Fin b.R, b.enL a r = decide (∃ j : Fin h, (b.m a j).1 = r))
    (σR : Equiv.Perm (Fin b.k → Bool))
    (hσR : ∀ j : Fin h, σR (binSrc0 hh j) = binPos b.k (b.m a j).2.1)
    (hswR : ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swR a) (Bank.net b.k) u = u ∘ σR.symm)
    (henR : ∀ r : Fin b.R, b.enR a r = decide (∃ j : Fin h, (b.m a j).2 = r))
    (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2))
    {κ : Type*} (E : Matrix (Bits (BinRtW b.R h w b.k)) κ ℂ)
    (hE : BinRtCleanWith b a E) :
    let pre := binRoutePre b.R h w b.k hh
    listOp pre.reverse *
      listOp (czReg (bankFhat b.m G) (binBankL b.R h w b.k) (binBankR b.R h w b.k)) *
      listOp pre * E =
      mono id (fun z => sgn (∑ j : Fin h,
        zbil (G a j) (z ∘ binSrcL b.R h w b.k j) (z ∘ binSrcR b.R h w b.k j))) * E := by
  intro pre
  have hActsL := ActsAs.map (f := embBinL (R := b.R) (h := h) (w := w) (k := b.k))
    embBinL_injective (actsAs_sideRoute b.R h w b.k hh)
  have hActsR := ActsAs.map (f := embBinR (R := b.R) (h := h) (w := w) (k := b.k))
    embBinR_injective (actsAs_sideRoute b.R h w b.k hh)
  have hActsPre : ActsAs pre (BinRtGood b a) (fun z => binRtRFn hh (binRtLFn hh z)) := by
    have hcomp := hActsL.append hActsR (fun z hz p => by
      show binRtLFn hh z (BinRtW.mid p) = false
      rw [binRtLFn_of_ne hh z _ (fun r i => by simp)]
      exact hz p)
    exact hcomp.congr (fun z hz p => hz.2.2.1 p) (fun _ _ => rfl)
  rw [listOp_czReg, hActsPre.conj_diag (binRoutePre_reverse_mul b.R h w b.k hh) _ E hE]
  apply Circ.mono_id_mul_congr E
  intro z x hzx
  have hz := hE z x hzx
  set zf := binRtRFn hh (binRtLFn hh z) with hzf
  have hL : ∀ p : Fin b.R × Fin w, bv (zf (BinRtW.bankL p.1 p.2)) =
      ∑ j : Fin h, if (b.m a j).1 = p.1 then bv (z (BinRtW.srcL j p.2)) else 0 := by
    intro p
    have h1 : zf (BinRtW.bankL p.1 p.2) = sideRouteFn hh (z ∘ embBinL) (SideRtW.bank p.1 p.2) := by
      rw [hzf, binRtRFn_of_ne hh _ _ (fun r i => by simp)]
      show binRtLFn hh z (embBinL (SideRtW.bank p.1 p.2)) = _
      rw [binRtLFn, embBinL_injective.extend_apply]
    rw [h1, sideRouteFn_bank_of_set hh (z ∘ embBinL) (fun j => (b.m a j).1) (hm.left_inj a)
      σL hσL (fun u => by
        have hsw' : (fun s => (z ∘ embBinL) (SideRtW.sw s)) = b.swL a := funext hz.2.2.2.1
        rw [hsw']; exact hswL u)
      (fun r => by
        show z (BinRtW.enL r) = _
        rw [hz.2.2.2.2.2.1 r, henL r])]
    have hb0 : (z ∘ embBinL) (SideRtW.bank p.1 p.2) = false := hz.1 p.1 p.2
    rw [hb0, bv_false, zero_add]
    rfl
  have hR : ∀ p : Fin b.R × Fin w, bv (zf (BinRtW.bankR p.1 p.2)) =
      ∑ j : Fin h, if (b.m a j).2 = p.1 then bv (z (BinRtW.srcR j p.2)) else 0 := by
    intro p
    have h1 : zf (BinRtW.bankR p.1 p.2) =
        sideRouteFn hh (binRtLFn hh z ∘ embBinR) (SideRtW.bank p.1 p.2) := by
      show binRtRFn hh (binRtLFn hh z) (embBinR (SideRtW.bank p.1 p.2)) = _
      rw [binRtRFn, embBinR_injective.extend_apply]
    have hswR' : (fun s => (binRtLFn hh z ∘ embBinR) (SideRtW.sw s)) = b.swR a := by
      funext s
      show binRtLFn hh z (BinRtW.swR s) = b.swR a s
      rw [binRtLFn_of_ne hh z _ (fun r i => by simp), hz.2.2.2.2.1 s]
    have henR' : ∀ r, (binRtLFn hh z ∘ embBinR) (SideRtW.en r) =
        decide (∃ j : Fin h, (b.m a j).2 = r) := by
      intro r
      show binRtLFn hh z (BinRtW.enR r) = _
      rw [binRtLFn_of_ne hh z _ (fun r' i => by simp), hz.2.2.2.2.2.2 r, henR r]
    rw [h1, sideRouteFn_bank_of_set hh (binRtLFn hh z ∘ embBinR) (fun j => (b.m a j).2)
      (hm.right_inj a) σR hσR (fun u => by rw [hswR']; exact hswR u) henR']
    have hb0 : (binRtLFn hh z ∘ embBinR) (SideRtW.bank p.1 p.2) = false := by
      show binRtLFn hh z (BinRtW.bankR p.1 p.2) = false
      rw [binRtLFn_of_ne hh z _ (fun r' i => by simp), hz.2.1 p.1 p.2]
    rw [hb0, bv_false, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (binRtLFn hh z ∘ embBinR) (SideRtW.src j p.2) = z (BinRtW.srcR j p.2) := by
      show binRtLFn hh z (BinRtW.srcR j p.2) = _
      rw [binRtLFn_of_ne hh z _ (fun r' i => by simp)]
    rw [hs]
  have hre : zbil (bankFhat b.m G) (zf ∘ binBankL b.R h w b.k) (zf ∘ binBankR b.R h w b.k) =
      ∑ p : Fin b.R × Fin w, ∑ p' : Fin b.R × Fin w,
        bankFhat0 b.m G p p' * bv (zf (BinRtW.bankL p.1 p.2)) * bv (zf (BinRtW.bankR p'.1 p'.2)) := by
    unfold zbil
    rw [← Equiv.sum_comp finProdFinEquiv]
    apply Finset.sum_congr rfl; intro p _
    rw [← Equiv.sum_comp finProdFinEquiv]
    apply Finset.sum_congr rfl; intro p' _
    simp [bankFhat, binBankL, binBankR]
  congr 1
  rw [hre, bankFhat0_phase hm G a (fun p => bv (zf (BinRtW.bankL p.1 p.2)))
    (fun p => bv (zf (BinRtW.bankR p.1 p.2)))
    (fun j i => bv (z (BinRtW.srcL j i))) (fun j i => bv (z (BinRtW.srcR j i))) hL hR]
  rfl

/-! ### Frozen `PackedBank.Routed` predicate and general verification theorem -/

/-- Full routing specification `PackedBank.Routed` (Lemma 6.2, Section 6.4): ONE common
elementary circuit `binRoutePre b.R h w b.k hh` independent of matching label `a : Fin M`,
taking `O(R)` control wires, charging temporary qubit preparations, verifying coherent copy +
arbitrary bank diagonal phase + clean uncomputation for every `a` and `G`, AND bridging directly
to `Bank.BatchW.Tests` + `Bank.BatchW.ancN ≤ K * b.R`. -/
def PackedBank.Routed {M h : ℕ} (b : PackedBank M h) (w K : ℕ) : Prop :=
  ∃ hh : h ≤ 2 ^ b.k,
    Fintype.card ((Bank.SwI b.k ⊕ Fin b.R) ⊕ (Bank.SwI b.k ⊕ Fin b.R)) ≤ K * b.R ∧
    let pre := binRoutePre b.R h w b.k hh
    (Circ.ofList pre).Elem ∧
    (Circ.ofList pre.reverse).Elem ∧
    Fintype.card (BinRtW b.R h w b.k) ≤ K * (w * b.R) ∧
    Fintype.card (BinRtW b.R h w b.k) + 2 * (Circ.ofList pre).opCount ≤ K * (w * b.R) ∧
    (∀ (a : Fin M) (G : Fin M → Fin h → Matrix (Fin w) (Fin w) (ZMod 2))
       (E : Matrix (Bits (BinRtW b.R h w b.k)) (Bits (BinRtW b.R h w b.k)) ℂ),
       BinRtCleanWith b a E →
       Circ.listOp pre.reverse *
         Circ.listOp (Circ.czReg (bankFhat b.m G) (binBankL b.R h w b.k) (binBankR b.R h w b.k)) *
         Circ.listOp pre * E =
         mono id (fun z => sgn (∑ j : Fin h,
           Circ.zbil (G a j) (z ∘ binSrcL b.R h w b.k j) (z ∘ binSrcR b.R h w b.k j))) * E) ∧
    Bank.BatchW.Tests b.m (b.router hh) ∧
    Bank.BatchW.ancN b.k b.R ≤ K * b.R

/-- This result holds under the hypotheses of `Graded.BankDet.PackedBank.routed_of_settings`. **General routing verification theorem**: any `PackedBank` whose `m` is an `IsBank` with
bin-injective endpoints, `(k + 1) * 2^k ≤ K₀ * R`, valid Beneš switch settings `swL/swR`
realising the left/right bin permutations, and enable flags `enL/enR` satisfies `b.Routed w K`
for every `w ≥ 1` and `K ≥ 37 * K₀ + 8`. -/
theorem PackedBank.routed_of_settings {M h K₀ K : ℕ} (b : PackedBank M h)
    (hm : Bank.IsBank b.m) (hh : h ≤ 2 ^ b.k)
    (hK0 : (b.k + 1) * 2 ^ b.k ≤ K₀ * b.R)
    (hK : 37 * K₀ + 8 ≤ K)
    (hL_inj : ∀ a, Function.Injective fun j => (b.m a j).1.1 % 2 ^ b.k)
    (hR_inj : ∀ a, Function.Injective fun j => (b.m a j).2.1 % 2 ^ b.k)
    (hswL : ∀ a, ∃ σL : Equiv.Perm (Fin b.k → Bool),
      (∀ j, σL (binSrc0 hh j) = binPos b.k (b.m a j).1.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swL a) (Bank.net b.k) u = u ∘ σL.symm)
    (hswR : ∀ a, ∃ σR : Equiv.Perm (Fin b.k → Bool),
      (∀ j, σR (binSrc0 hh j) = binPos b.k (b.m a j).2.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swR a) (Bank.net b.k) u = u ∘ σR.symm)
    (henL : ∀ a r, b.enL a r = decide (∃ j, (b.m a j).1 = r))
    (henR : ∀ a r, b.enR a r = decide (∃ j, (b.m a j).2 = r))
    (w : ℕ) (hw : 0 < w) :
    b.Routed w K := by
  have h2k_le : 2 ^ b.k ≤ K₀ * b.R := by
    have : 2 ^ b.k ≤ (b.k + 1) * 2 ^ b.k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact le_trans this hK0
  have hk2k_le : b.k * 2 ^ b.k ≤ K₀ * b.R := by
    have : b.k * 2 ^ b.k ≤ (b.k + 1) * 2 ^ b.k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact le_trans this hK0
  have hh_le : h ≤ K₀ * b.R := le_trans hh h2k_le
  have hctrl : Fintype.card ((Bank.SwI b.k ⊕ Fin b.R) ⊕ (Bank.SwI b.k ⊕ Fin b.R)) ≤ K * b.R := by
    simp only [Fintype.card_sum, Bank.card_SwI, Fintype.card_fin]
    have h1 : 2 * (b.k * 2 ^ b.k + b.R) ≤ (2 * K₀ + 2) * b.R := by nlinarith
    have h2 : (2 * K₀ + 2) * b.R ≤ K * b.R := Nat.mul_le_mul_right b.R (by omega)
    omega
  have htot : Fintype.card (BinRtW b.R h w b.k) +
      2 * (Circ.ofList (binRoutePre b.R h w b.k hh)).opCount ≤ K * (w * b.R) := by
    rw [card_BinRtW, binRoutePre_opCount]
    have hhw : h * w ≤ K₀ * (w * b.R) := by
      calc h * w ≤ (K₀ * b.R) * w := Nat.mul_le_mul_right w hh_le
        _ = K₀ * (w * b.R) := by ring
    have hw_k2k : w * (b.k * 2 ^ b.k) ≤ K₀ * (w * b.R) := by
      calc w * (b.k * 2 ^ b.k) ≤ w * (K₀ * b.R) := Nat.mul_le_mul_left w hk2k_le
        _ = K₀ * (w * b.R) := by ring
    have h1w : 1 ≤ w := hw
    have h2k_w : 2 ^ b.k ≤ K₀ * (w * b.R) := by
      calc 2 ^ b.k ≤ K₀ * b.R := h2k_le
        _ = K₀ * (1 * b.R) := by ring
        _ ≤ K₀ * (w * b.R) := Nat.mul_le_mul_left K₀ (Nat.mul_le_mul_right b.R h1w)
    have hk2k_w : b.k * 2 ^ b.k ≤ K₀ * (w * b.R) := by
      calc b.k * 2 ^ b.k ≤ K₀ * b.R := hk2k_le
        _ = K₀ * (1 * b.R) := by ring
        _ ≤ K₀ * (w * b.R) := Nat.mul_le_mul_left K₀ (Nat.mul_le_mul_right b.R h1w)
    have hR_w : b.R ≤ w * b.R := Nat.le_mul_of_pos_left b.R hw
    have h37 : (37 * K₀ + 8) * (w * b.R) ≤ K * (w * b.R) := Nat.mul_le_mul_right _ hK
    have hexpand :
        2 * (h * w) + 2 * (b.R * w) + 2 ^ b.k + 2 * (b.k * 2 ^ b.k) + 2 * b.R +
        2 * (2 * (w * (2 * h + 6 * (b.k * 2 ^ b.k) + b.R))) =
        10 * (h * w) + 6 * (w * b.R) + 2 ^ b.k + 2 * (b.k * 2 ^ b.k) + 2 * b.R +
        24 * (w * (b.k * 2 ^ b.k)) := by ring
    rw [hexpand]
    calc 10 * (h * w) + 6 * (w * b.R) + 2 ^ b.k + 2 * (b.k * 2 ^ b.k) + 2 * b.R +
          24 * (w * (b.k * 2 ^ b.k))
        ≤ (37 * K₀ + 8) * (w * b.R) := by nlinarith
      _ ≤ K * (w * b.R) := h37
  have hcard_le : Fintype.card (BinRtW b.R h w b.k) ≤ K * (w * b.R) :=
    le_trans (Nat.le_add_right _ _) htot
  have hanc : Bank.BatchW.ancN b.k b.R ≤ K * b.R := by
    unfold Bank.BatchW.ancN
    have h1 : 2 ^ b.k + 2 * (b.k * 2 ^ b.k + 3 * b.R) ≤ (3 * K₀ + 6) * b.R := by nlinarith
    have h2 : (3 * K₀ + 6) * b.R ≤ K * b.R := Nat.mul_le_mul_right b.R (by omega)
    omega
  refine ⟨hh, hctrl, binRoutePre_elem b.R h w b.k hh, binRoutePre_reverse_elem b.R h w b.k hh,
    hcard_le, htot, ?_, binRouterOf_tests hh hL_inj hR_inj, hanc⟩
  intro a G E hE
  obtain ⟨σL, hσL, hswL'⟩ := hswL a
  obtain ⟨σR, hσR, hswR'⟩ := hswR a
  exact binRoutePre_phase b hm hh a σL hσL hswL' (henL a) σR hσR hswR' (henR a) G E hE

/-! ### Canonical `PackedBank` from `distBank` + `Bank.setD` (End-to-End Lemma 6.2 Math) -/

/-- Canonical `PackedBank` equipped with `Bank.setD` Beneš settings for any bin-distinct bank. -/
def mkPackedBank {R M h k : ℕ} (hh : h ≤ 2 ^ k) (m : Fin M → Fin h → Fin R × Fin R) :
    PackedBank M h where
  R := R
  k := k
  m := m
  swL a := Bank.setD k (Bank.extPerm (binSrc0 hh) (fun j => binPos k (m a j).1.1))
  swR a := Bank.setD k (Bank.extPerm (binSrc0 hh) (fun j => binPos k (m a j).2.1))
  enL a r := decide (∃ j : Fin h, (m a j).1 = r)
  enR a r := decide (∃ j : Fin h, (m a j).2 = r)

theorem mkPackedBank_routed {R M h k K₀ K : ℕ} (hh : h ≤ 2 ^ k)
    {m : Fin M → Fin h → Fin R × Fin R} (hm : Bank.IsBank m)
    (hK0 : (k + 1) * 2 ^ k ≤ K₀ * R) (hK : 37 * K₀ + 8 ≤ K)
    (hL_inj : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hR_inj : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k)
    (w : ℕ) (hw : 0 < w) :
    (mkPackedBank hh m).Routed w K := by
  refine PackedBank.routed_of_settings (mkPackedBank hh m) hm hh hK0 hK hL_inj hR_inj
    (fun a => ⟨Bank.extPerm (binSrc0 hh) (fun j => binPos k (m a j).1.1),
      fun j => Bank.extPerm_spec (binSrc0 hh) (fun j => binPos k (m a j).1.1)
        (binSrc0_injective hh) (binPos_injective_of_mod_injective (hL_inj a)) j,
      fun u => Bank.setD_spec k _ u⟩)
    (fun a => ⟨Bank.extPerm (binSrc0 hh) (fun j => binPos k (m a j).2.1),
      fun j => Bank.extPerm_spec (binSrc0 hh) (fun j => binPos k (m a j).2.1)
        (binSrc0_injective hh) (binPos_injective_of_mod_injective (hR_inj a)) j,
      fun u => Bank.setD_spec k _ u⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) w hw

private lemma distPackedBank_of_bank {M h R k K₀ K : ℕ} {Q γ : ℝ}
    (m : Fin M → Fin h → Fin R × Fin R)
    (hQpos : 0 < Q) (hK₀K : K₀ ≤ K) (hK : 37 * K₀ + 8 ≤ K)
    (hQR : Q ≤ (R : ℝ)) (hRhi : (R : ℝ) ≤ (1 + (K₀ : ℝ) * Q ^ (-γ)) * Q)
    (hh2k : h ≤ 2 ^ k) (hkcost : (k + 1) * 2 ^ k ≤ K₀ * R)
    (hisBank : Bank.IsBank m)
    (hinjL : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hinjR : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k) :
    ∃ b : PackedBank M h,
      Q ≤ (b.R : ℝ) ∧
      (b.R : ℝ) ≤ (1 + (K : ℝ) * Q ^ (-γ)) * Q ∧
      Bank.IsBank b.m ∧
      ∀ w : ℕ, 0 < w → b.Routed w K := by
  refine ⟨mkPackedBank hh2k m, hQR, ?_, hisBank, fun w hw =>
    mkPackedBank_routed hh2k hisBank hkcost hK hinjL hinjR w hw⟩
  have hK₀Kr : (K₀ : ℝ) ≤ K := by exact_mod_cast hK₀K
  calc (R : ℝ) ≤ (1 + (K₀ : ℝ) * Q ^ (-γ)) * Q := hRhi
    _ ≤ (1 + (K : ℝ) * Q ^ (-γ)) * Q := by gcongr

/-- This result holds under the hypotheses of `Graded.BankDet.distPackedBank_spec`. **Combined mathematical Lemma 6.2 theorem**: for every rational `0 < θ < 1`, there exist
`K > 0`, `γ > 0` such that for all `M, h > 0` with `Q = √(M h) ≥ K` and `h ≤ Q^{1 - θ}`,
`mkPackedBank` on `distBank θ M h` yields a `PackedBank` satisfying
`Q ≤ R ≤ (1 + K Q^{-γ}) Q`, `Bank.IsBank b.m`, and `∀ w > 0, b.Routed w K`. -/
theorem distPackedBank_spec (θ : ℚ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (K : ℕ) (γ : ℝ), 0 < K ∧ 0 < γ ∧
      ∀ M h : ℕ, 0 < M → 0 < h →
        let Q := Real.sqrt ((M : ℝ) * h)
        (K : ℝ) ≤ Q →
        (h : ℝ) ≤ Q ^ (1 - (θ : ℝ)) →
        ∃ b : PackedBank M h,
          Q ≤ (b.R : ℝ) ∧
          (b.R : ℝ) ≤ (1 + (K : ℝ) * Q ^ (-γ)) * Q ∧
          Bank.IsBank b.m ∧
          ∀ w : ℕ, 0 < w → b.Routed w K := by
  obtain ⟨γ, K₀, hγ, hK₀, hspec⟩ := distBank_spec θ hθ0 hθ1
  refine ⟨37 * K₀ + 8, γ, by omega, hγ, ?_⟩
  intro M h hM hh Q hKQ hhQ
  have hK₀Q : (K₀ : ℝ) ≤ Q := le_trans (by exact_mod_cast (by omega : K₀ ≤ 37 * K₀ + 8)) hKQ
  have hQpos : 0 < Q := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < 37 * K₀ + 8)) hKQ
  obtain ⟨hQR, hRhi, hh2k, hkcost, _, hisBank, hinjL, hinjR⟩ := hspec M h hM hh hK₀Q hhQ
  exact distPackedBank_of_bank (distBank θ M h) hQpos (by omega) le_rfl hQR hRhi hh2k hkcost
    hisBank hinjL hinjR

end Graded.BankDet
