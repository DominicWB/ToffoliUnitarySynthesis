import GradedSynthesis.Closures.BitMachine.BankDet.BankConstruction

/-!
# Copying registers to the endpoints of a selected matching

The routing part of the lemma on the construction and routing of induced matchings (Appendix C):
given the matching label, `h` ordered pairs of `w`-qubit registers are copied coherently to the
corresponding endpoints, and the copies are erased after an arbitrary diagonal phase on the two
sides, with `O(w R)` elementary operations and qubits and `O(R)` control bits.

* `copied b a z` is the basis state `z` after the copies for matching `a`: position `r` on the left
  holds the `j`-th left register when `r` is the left endpoint of the `j`-th edge of matching `a`,
  and zero when `r` is not an endpoint; the same on the right.
* `Routes b w K` states the claim for a bank `b` with its ordering and control settings. One gate
  list serves all labels, so the statement includes superpositions of labels: the operator acts on
  a label register, which is unchanged, together with the wires of the circuit.
* `routes_mkDetPackedBank` proves it for the bank with the switch settings computed by the
  deterministic compiler for the switching network.
-/

namespace Graded.Paper.InducedMatchings

open Graded.BankDet Graded.Circ Matrix
open scoped Kronecker BigOperators

variable {M h w : ℕ}

/-- The register contents of the `R` positions on the left. -/
def leftSide (b : PackedBank M h) (z : Bits (BinRtW b.R h w b.k)) (r : Fin b.R) : Bits (Fin w) :=
  fun i => z (BinRtW.bankL r i)

/-- The register contents of the `R` positions on the right. -/
def rightSide (b : PackedBank M h) (z : Bits (BinRtW b.R h w b.k)) (r : Fin b.R) : Bits (Fin w) :=
  fun i => z (BinRtW.bankR r i)

/-- The basis state after copying the `h` ordered pairs of registers to the endpoints of
matching `a`. All other wires keep their values. -/
def copied (b : PackedBank M h) (a : Fin M) (z : Bits (BinRtW b.R h w b.k)) :
    Bits (BinRtW b.R h w b.k)
  | .bankL r i => decide (∃ j, (b.m a j).1 = r ∧ z (.srcL j i) = true)
  | .bankR r i => decide (∃ j, (b.m a j).2 = r ∧ z (.srcR j i) = true)
  | u => z u

/-- At the left endpoint of its `j`-th edge the matching receives the `j`-th left register. -/
lemma leftSide_copied {b : PackedBank M h} (hm : Bank.IsBank b.m) (a : Fin M) (j : Fin h)
    (z : Bits (BinRtW b.R h w b.k)) :
    leftSide b (copied b a z) (b.m a j).1 = fun i => z (.srcL j i) := by
  funext i
  simp only [leftSide, copied]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun ⟨j', h1, h2⟩ => hm.left_inj a h1 ▸ h2, fun h' => ⟨j, rfl, h'⟩⟩

/-- At the right endpoint of its `j`-th edge the matching receives the `j`-th right register. -/
lemma rightSide_copied {b : PackedBank M h} (hm : Bank.IsBank b.m) (a : Fin M) (j : Fin h)
    (z : Bits (BinRtW b.R h w b.k)) :
    rightSide b (copied b a z) (b.m a j).2 = fun i => z (.srcR j i) := by
  funext i
  simp only [rightSide, copied]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun ⟨j', h1, h2⟩ => hm.right_inj a h1 ▸ h2, fun h' => ⟨j, rfl, h'⟩⟩

/-- **Routing to the selected matching** for a bank `b` with its ordering and control settings, at
register width `w` and with constant `K`. There is one list `pre` of elementary gates such that:

* the number of control bits (switch settings and endpoint flags) is at most `K R`;
* the number of wires plus the number of gates of `pre` and of its reverse is at most `K w R`;
* when the control bits hold the settings of matching `a` and all positions and intermediate wires
  are zero (`BinRtGood b a`), `pre` maps the basis state `z` to `copied b a z`;
* for every diagonal phase `Φ` depending on the contents of both sides, `pre`, then the phase,
  then the reverse of `pre` multiplies each such basis state by the phase of the copies and
  restores it. This holds for all states, with the matching label in superposition. -/
def Routes (b : PackedBank M h) (w K : ℕ) : Prop :=
  ∃ pre : List (Gate (BinRtW b.R h w b.k)),
    (∀ g ∈ pre, g.Elem) ∧
    Fintype.card ((Bank.SwI b.k ⊕ Fin b.R) ⊕ (Bank.SwI b.k ⊕ Fin b.R)) ≤ K * b.R ∧
    Fintype.card (BinRtW b.R h w b.k) + 2 * pre.length ≤ K * (w * b.R) ∧
    (∀ a, ActsAs pre (BinRtGood b a) (copied b a)) ∧
    ∀ (Φ : (Fin b.R → Bits (Fin w)) → (Fin b.R → Bits (Fin w)) → ℂ) {κ : Type}
      (E : Matrix (Fin M × Bits (BinRtW b.R h w b.k)) κ ℂ),
      (∀ a z k, E (a, z) k ≠ 0 → BinRtGood b a z) →
      ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ
        (listOp pre.reverse * mono id (fun z => Φ (leftSide b z) (rightSide b z)) *
          listOp pre)) * E =
      Matrix.of fun az k =>
        Φ (leftSide b (copied b az.1 az.2)) (rightSide b (copied b az.1 az.2)) * E az k

/-- The value of a copied bit as a sum over the edges. -/
private lemma bv_decide_exists {R : ℕ} {ℓ : Fin h → Fin R} (hℓ : Function.Injective ℓ)
    (u : Fin h → Bool) (r : Fin R) :
    bv (decide (∃ j, ℓ j = r ∧ u j = true)) = ∑ j, if ℓ j = r then bv (u j) else 0 := by
  by_cases hr : ∃ j, ℓ j = r
  · obtain ⟨j, rfl⟩ := hr
    rw [Finset.sum_eq_single j (fun j' _ hj' => if_neg fun e => hj' (hℓ e))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨j', h1, h2⟩ => hℓ h1 ▸ h2, fun h' => ⟨j, rfl, h'⟩⟩
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun e => hr ⟨j, e⟩,
      decide_eq_false fun ⟨j, h1, _⟩ => hr ⟨j, h1⟩]
    rfl

private noncomputable def leftFn {R h w k : ℕ} (hh : h ≤ 2 ^ k)
    (z : Bits (BinRtW R h w k)) : Bits (BinRtW R h w k) :=
  Function.extend embBinL (sideRouteFn hh (z ∘ embBinL)) z

private noncomputable def rightFn {R h w k : ℕ} (hh : h ≤ 2 ^ k)
    (z : Bits (BinRtW R h w k)) : Bits (BinRtW R h w k) :=
  Function.extend embBinR (sideRouteFn hh (z ∘ embBinR)) z

private lemma leftFn_of_ne {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (BinRtW R h w k))
    (u : BinRtW R h w k) (hu : ∀ r i, BinRtW.bankL r i ≠ u) : leftFn hh z u = z u := by
  by_cases hex : ∃ x, embBinL x = u
  · obtain ⟨x, rfl⟩ := hex
    rw [leftFn, embBinL_injective.extend_apply]
    cases x with
    | bank r i => exact absurd rfl (hu r i)
    | _ => rfl
  · rw [leftFn, Function.extend_apply' _ _ _ hex]

private lemma rightFn_of_ne {R h w k : ℕ} (hh : h ≤ 2 ^ k) (z : Bits (BinRtW R h w k))
    (u : BinRtW R h w k) (hu : ∀ r i, BinRtW.bankR r i ≠ u) : rightFn hh z u = z u := by
  by_cases hex : ∃ x, embBinR x = u
  · obtain ⟨x, rfl⟩ := hex
    rw [rightFn, embBinR_injective.extend_apply]
    cases x with
    | bank r i => exact absurd rfl (hu r i)
    | _ => rfl
  · rw [rightFn, Function.extend_apply' _ _ _ hex]

/-- The routing circuit copies the registers to the endpoints of matching `a`, for any switch
settings that realise the two permutations of the bins and the endpoint flags. -/
theorem actsAs_binRoutePre (b : PackedBank M h) (hm : Bank.IsBank b.m) (hh : h ≤ 2 ^ b.k)
    (a : Fin M)
    (hswL : ∃ σ : Equiv.Perm (Fin b.k → Bool),
      (∀ j, σ (binSrc0 hh j) = binPos b.k (b.m a j).1.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swL a) (Bank.net b.k) u = u ∘ σ.symm)
    (hswR : ∃ σ : Equiv.Perm (Fin b.k → Bool),
      (∀ j, σ (binSrc0 hh j) = binPos b.k (b.m a j).2.1) ∧
      ∀ u : (Fin b.k → Bool) → Bool, Bank.runSw (b.swR a) (Bank.net b.k) u = u ∘ σ.symm)
    (henL : ∀ r, b.enL a r = decide (∃ j, (b.m a j).1 = r))
    (henR : ∀ r, b.enR a r = decide (∃ j, (b.m a j).2 = r)) :
    ActsAs (binRoutePre b.R h w b.k hh) (BinRtGood b a) (copied b a) := by
  obtain ⟨σL, hσL, hswL⟩ := hswL
  obtain ⟨σR, hσR, hswR⟩ := hswR
  have hActsL := ActsAs.map (f := embBinL (R := b.R) (h := h) (w := w) (k := b.k))
    embBinL_injective (actsAs_sideRoute b.R h w b.k hh)
  have hActsR := ActsAs.map (f := embBinR (R := b.R) (h := h) (w := w) (k := b.k))
    embBinR_injective (actsAs_sideRoute b.R h w b.k hh)
  have hcomp := hActsL.append hActsR (fun z hz p => by
    show leftFn hh z (BinRtW.mid p) = false
    rw [leftFn_of_ne hh z _ (fun r i => by simp)]
    exact hz p)
  refine hcomp.congr (fun z hz p => hz.2.2.1 p) (fun z hz => ?_)
  show rightFn hh (leftFn hh z) = copied b a z
  have hother : ∀ u, (∀ r i, BinRtW.bankL r i ≠ u) → (∀ r i, BinRtW.bankR r i ≠ u) →
      rightFn hh (leftFn hh z) u = z u := fun u h1 h2 => by
    rw [rightFn_of_ne hh _ u h2, leftFn_of_ne hh _ u h1]
  funext u
  cases u with
  | bankL r i =>
    rw [rightFn_of_ne hh _ _ (fun r i => by simp)]
    apply bv_inj
    show bv (leftFn hh z (embBinL (SideRtW.bank r i))) = _
    rw [leftFn, embBinL_injective.extend_apply,
      sideRouteFn_bank_of_set hh (z ∘ embBinL) (fun j => (b.m a j).1) (hm.left_inj a)
        σL hσL (fun u => by
          have hsw' : (fun s => (z ∘ embBinL) (SideRtW.sw s)) = b.swL a := funext hz.2.2.2.1
          rw [hsw']; exact hswL u)
        (fun r => by
          show z (BinRtW.enL r) = _
          rw [hz.2.2.2.2.2.1 r, henL r])]
    have hb0 : (z ∘ embBinL) (SideRtW.bank r i) = false := hz.1 r i
    rw [hb0, bv_false, zero_add]
    exact (bv_decide_exists (hm.left_inj a) (fun j => z (.srcL j i)) r).symm
  | bankR r i =>
    apply bv_inj
    show bv (rightFn hh (leftFn hh z) (embBinR (SideRtW.bank r i))) = _
    have hsw' : (fun s => (leftFn hh z ∘ embBinR) (SideRtW.sw s)) = b.swR a := by
      funext s
      show leftFn hh z (BinRtW.swR s) = b.swR a s
      rw [leftFn_of_ne hh z _ (fun r i => by simp), hz.2.2.2.2.1 s]
    have hen' : ∀ r, (leftFn hh z ∘ embBinR) (SideRtW.en r) =
        decide (∃ j : Fin h, (b.m a j).2 = r) := by
      intro r
      show leftFn hh z (BinRtW.enR r) = _
      rw [leftFn_of_ne hh z _ (fun r' i => by simp), hz.2.2.2.2.2.2 r, henR r]
    rw [rightFn, embBinR_injective.extend_apply,
      sideRouteFn_bank_of_set hh (leftFn hh z ∘ embBinR) (fun j => (b.m a j).2)
        (hm.right_inj a) σR hσR (fun u => by rw [hsw']; exact hswR u) hen']
    have hb0 : (leftFn hh z ∘ embBinR) (SideRtW.bank r i) = false := by
      show leftFn hh z (BinRtW.bankR r i) = false
      rw [leftFn_of_ne hh z _ (fun r' i => by simp), hz.2.1 r i]
    rw [hb0, bv_false, zero_add]
    refine Eq.trans ?_ (bv_decide_exists (hm.right_inj a) (fun j => z (.srcR j i)) r).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : (leftFn hh z ∘ embBinR) (SideRtW.src j i) = z (BinRtW.srcR j i) := by
      show leftFn hh z (BinRtW.srcR j i) = _
      rw [leftFn_of_ne hh z _ (fun r' i => by simp)]
    rw [hs]
  | _ => exact hother _ (fun r i => by simp) (fun r i => by simp)

/-- **Coherent copies and their erasure**, from the settings and the counts. -/
theorem routes_of_settings {K : ℕ} (b : PackedBank M h) (hh : h ≤ 2 ^ b.k)
    (hacts : ∀ a, ActsAs (binRoutePre b.R h w b.k hh) (BinRtGood b a) (copied b a))
    (hctrl : Fintype.card ((Bank.SwI b.k ⊕ Fin b.R) ⊕ (Bank.SwI b.k ⊕ Fin b.R)) ≤ K * b.R)
    (htot : Fintype.card (BinRtW b.R h w b.k) +
      2 * (Circ.ofList (binRoutePre b.R h w b.k hh)).opCount ≤ K * (w * b.R)) :
    Routes b w K := by
  refine ⟨binRoutePre b.R h w b.k hh, ?_, hctrl, ?_, hacts, ?_⟩
  · intro g hg
    simp only [binRoutePre, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
    · exact (sideRoute_elem b.R h w b.k hh g' hg').map embBinL_injective
    · exact (sideRoute_elem b.R h w b.k hh g' hg').map embBinR_injective
  · rwa [opCount_ofList] at htot
  · intro Φ κ E hE
    have key : ∀ a, listOp (binRoutePre b.R h w b.k hh).reverse *
        mono id (fun z => Φ (leftSide b z) (rightSide b z)) *
        listOp (binRoutePre b.R h w b.k hh) * (Matrix.of fun z k => E (a, z) k) =
        mono id (fun z => Φ (leftSide b (copied b a z)) (rightSide b (copied b a z))) *
          Matrix.of fun z k => E (a, z) k := fun a =>
      (hacts a).conj_diag (binRoutePre_reverse_mul b.R h w b.k hh)
        (fun z => Φ (leftSide b z) (rightSide b z)) _ (fun z k hz => hE a z k hz)
    ext ⟨a, z⟩ k
    have hk := congrFun (congrFun (key a) z) k
    rw [mono_id_eq_diagonal, mono_id_eq_diagonal, Matrix.diagonal_mul] at hk
    rw [mono_id_eq_diagonal, Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single a]
    · rw [Matrix.of_apply]
      simp only [Matrix.of_apply] at hk
      rw [← hk, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Matrix.of_apply]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun z' _ => ?_
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne (Ne.symm ha'), zero_mul, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Routing for the constructed bank.** The switch settings are those computed by the
deterministic compiler for the switching network with `2 ^ k` bins. -/
theorem routes_mkDetPackedBank {R k K₀ K : ℕ} (hh : h ≤ 2 ^ k)
    {m : Fin M → Fin h → Fin R × Fin R} (hm : Bank.IsBank m)
    (hK0 : (k + 1) * 2 ^ k ≤ K₀ * R) (hK : 37 * K₀ + 8 ≤ K)
    (hL_inj : ∀ a, Function.Injective fun j => (m a j).1.1 % 2 ^ k)
    (hR_inj : ∀ a, Function.Injective fun j => (m a j).2.1 % 2 ^ k)
    (w : ℕ) (hw : 0 < w) :
    Routes (mkDetPackedBank hh m) w K := by
  obtain ⟨_, hctrl, -, -, -, htot, -, -, -⟩ :=
    mkDetPackedBank_routed hh hm hK0 hK hL_inj hR_inj w hw
  refine routes_of_settings (mkDetPackedBank hh m) hh (fun a => ?_) hctrl htot
  refine actsAs_binRoutePre (mkDetPackedBank hh m) hm hh a ?_ ?_ (fun _ => rfl) (fun _ => rfl)
  · let f : Fin h → Fin (2 ^ k) := fun j => ⟨(m a j).1.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hf : Function.Injective f := fun j₁ j₂ e => hL_inj a (congrArg Fin.val e)
    exact ⟨permToBits k (extPermNat hh f h), fun j => permToBits_extPermNat hh f hf j,
      fun u => runSw_benesSw k (extPermNat hh f h) u⟩
  · let f : Fin h → Fin (2 ^ k) := fun j => ⟨(m a j).2.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hf : Function.Injective f := fun j₁ j₂ e => hR_inj a (congrArg Fin.val e)
    exact ⟨permToBits k (extPermNat hh f h), fun j => permToBits_extPermNat hh f hf j,
      fun u => runSw_benesSw k (extPermNat hh f h) u⟩

end Graded.Paper.InducedMatchings
