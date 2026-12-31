import GradedSynthesis.Bank.Packing
import GradedSynthesis.BankD.Rate
import GradedSynthesis.BankD.SearchOps
import GradedSynthesis.Gen.PlanBankCost
import GradedSynthesis.Gen.PlanLev
import GradedSynthesis.Gen.BankBatch

/-!
# Full Lemma 6.2: packing, coherent routing, and deterministic polynomial construction

This file bundles all three clauses of Lemma 6.2 into `BankD.PackingFullStatement` and proves it
unconditionally (`BankD.packingFullStatement`) for every rational `0 < θ < 1`:

1. **Packing**: for `Q = √(M h) ≥ Q₀` and `h ≤ Q^{1 - θ}`, a bank side `R` with
   `Q ≤ R ≤ (1 + A Q^{-γ}) Q` and `M` edge-disjoint induced matchings of size `h`
   (`Bank.IsBank`, `InducedMatchings R M h`), produced deterministically by `BankD.searchBank`.
2. **Coherent copy/erase routing**: using `BankD.binRouter`, copying `h` ordered pairs of
   `w`-qubit registers into zero bank registers at the endpoints `(m a j).1, (m a j).2` of
   matching `a` under the support hypotheses of `Graded.BankD.route_pair_copy_erase`. Copy and
   reversal cost at most `22 w R` gates each (`44 w R` together, excluding the phase), with `≤ 4 w R + 10 R` qubits and `≤ 8 R` control
   bits (and passing `Bank.BatchW.Tests` with `Bank.BatchW.ancN rt.k R ≤ 9 R`).
3. **Deterministic polynomial-time construction**: a counted deterministic computation
   `BankD.packAllC q M h : Exec.Cnt (...)` computing the graph (`R` and ordered matching table
   `bankTab m`), the bin router (`kB R` and bin indices), and the exact routing control settings
   (`BatchW.ancSet m rt a`, i.e. switch settings and link enables) for all `M` matchings in
   `≤ C_det (M h + 1)^{K_det}` bit operations.
-/

open Matrix

namespace Graded

namespace Bank

namespace Router

variable {R h q : ℕ} (rt : Router R h)

lemma fred_elem {ι : Type*} [DecidableEq ι] {c x y : ι} (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) :
    ∀ g ∈ fred c x y, g.Elem := by
  intro g hg
  simp only [fred, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Ne.symm hxy
  · exact ⟨hcx, hcy, hxy⟩
  · exact Ne.symm hxy

lemma cpG_elem (b : Fin q) : ∀ g ∈ (rt.cpG b : List (Gate (RtW R h q rt.k))), g.Elem := by
  intro g hg
  simp only [cpG, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  simp [Gate.Elem]

lemma netG_elem : ∀ g ∈ (rt.netG : List (Gate (RtW R h q rt.k))), g.Elem := by
  intro g hg
  simp only [netG, List.mem_flatMap] at hg
  obtain ⟨s, hs, hgf⟩ := hg
  have hne : s.2.1 ≠ s.2.2 := net_ne rt.k s hs
  exact fred_elem (by simp) (by simp) (by intro h; exact hne (RtW.mid.inj h)) g hgf

lemma lkT_elem (b : Fin q) :
    ∀ g ∈ ((rt.lkT b).map Circ.tofOf : List (Gate (RtW R h q rt.k))), g.Elem := by
  intro g hg
  simp only [lkT, List.mem_map, List.mem_flatMap] at hg
  obtain ⟨_, ⟨_, _, _, _, rfl⟩, rfl⟩ := hg
  simp [Circ.tofOf, Gate.Elem]

lemma planeG_elem (b : Fin q) : ∀ g ∈ (rt.planeG b : List (Gate (RtW R h q rt.k))), g.Elem := by
  intro g hg
  simp only [planeG, List.mem_append, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact rt.cpG_elem b g hg
  · exact rt.netG_elem g hg
  · exact rt.lkT_elem b g hg
  · exact rt.netG_elem g hg
  · exact rt.cpG_elem b g hg

/-- Every gate in `rt.route` is elementary (`Gate.Elem`). -/
theorem route_elem : (Circ.ofList (rt.route (q := q))).Elem :=
  Circ.elem_ofList fun g hg => by
    simp only [route, List.mem_flatMap] at hg
    obtain ⟨b, _, hb⟩ := hg
    exact rt.planeG_elem b g hb

/-- When bank registers start at `0`, `rt.routeFn` copies `src j b` to `bank r b` iff `ℓ j = r`. -/
lemma routeFn_bank_of_zero (z : Bits (RtW R h q rt.k)) (ℓ : Fin h → Fin R)
    (hℓ : Function.Injective ℓ) (hA : rt.Asg ℓ)
    (hbk : ∀ r b, z (RtW.bank r b) = false)
    (hsw : ∀ s, z (RtW.sw s) = rt.swSet ℓ s)
    (hen : ∀ r l, z (RtW.en r l) = rt.enSet ℓ r l) (r : Fin R) (b : Fin q) :
    rt.routeFn z (RtW.bank r b) =
      if h : ∃ j : Fin h, ℓ j = r then z (RtW.src h.choose b) else false := by
  have hbv := rt.routeFn_bank_of_set z ℓ hℓ hA hsw hen r b
  rw [hbk r b, show bv false = 0 from rfl, zero_add] at hbv
  have hsum : (∑ j : Fin h, if ℓ j = r then bv (z (RtW.src j b)) else 0) =
      bv (if h : ∃ j : Fin h, ℓ j = r then z (RtW.src h.choose b) else false) := by
    by_cases hr : ∃ j : Fin h, ℓ j = r
    · rw [dif_pos hr]
      have hj := hr.choose_spec
      rw [Finset.sum_eq_single hr.choose]
      · rw [if_pos hj]
      · intro j' _ hj'
        rw [if_neg fun e => hj' (hℓ (e.trans hj.symm))]
      · simp
    · rw [dif_neg hr]
      exact Finset.sum_eq_zero fun j _ => if_neg fun e => hr ⟨j, e⟩
  rw [hsum] at hbv
  cases h1 : rt.routeFn z (RtW.bank r b) <;>
    cases h2 : (if h : ∃ j : Fin h, ℓ j = r then z (RtW.src h.choose b) else false) <;>
    simp_all [bv]

end Router

end Bank

namespace BankD

open Bank Exec Gen Gen.Plan Gen.Bank

/-! ### Coherent copy/erase routing for `h` ordered pairs of `w`-qubit registers -/

/-- The paired routing wires for copying `h` ordered pairs of `w`-qubit registers into left and
right bank registers of size `R`. -/
abbrev PairRtW (R h w k : ℕ) : Type := RtW R h w k ⊕ RtW R h w k

/-- Elementary classical gate list copying `h` ordered pairs of `w`-qubit registers into the left
and right bank registers via `rt`. -/
noncomputable def copyPair {R h w : ℕ} (rt : Router R h) :
    List (Gate (PairRtW R h w rt.k)) :=
  (rt.route (q := w)).map (Gate.map Sum.inl) ++ (rt.route (q := w)).map (Gate.map Sum.inr)

/-- Clean state condition for paired routing on matching `a` of bank `m`: clean intermediate wires,
zero bank registers, and the routing control settings of `(m a ·).1` and `(m a ·).2` loaded. -/
def PairGood {R M h w : ℕ} (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) (a : Fin M)
    (z : Bits (PairRtW R h w rt.k)) : Prop :=
  rt.Clean (z ∘ Sum.inl) ∧ rt.Clean (z ∘ Sum.inr) ∧
  (∀ r b, z (Sum.inl (RtW.bank r b)) = false) ∧
  (∀ r b, z (Sum.inr (RtW.bank r b)) = false) ∧
  (∀ s, z (Sum.inl (RtW.sw s)) = rt.swSet (BatchW.lstL m a) s) ∧
  (∀ r l, z (Sum.inl (RtW.en r l)) = rt.enSet (BatchW.lstL m a) r l) ∧
  (∀ s, z (Sum.inr (RtW.sw s)) = rt.swSet (BatchW.lstR m a) s) ∧
  (∀ r l, z (Sum.inr (RtW.en r l)) = rt.enSet (BatchW.lstR m a) r l)

/-- Endpoint-copied bank contents from an injective destination list `ℓ : Fin h → Fin R`. -/
noncomputable def copiedBank {R h w : ℕ} (ℓ : Fin h → Fin R)
    (src : Fin h → Fin w → Bool) (p : Fin R × Fin w) : Bool := by
  classical
  exact if h : ∃ j : Fin h, ℓ j = p.1 then src h.choose p.2 else false

lemma copyPair_classical {R h w : ℕ} (rt : Router R h) :
    ∀ g ∈ copyPair (w := w) rt, Circ.Classical g := by
  intro g hg
  simp only [copyPair, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩
  · have h' := rt.route_classical g' hg'
    cases g' <;> simpa [Circ.Classical, Gate.map] using h'
  · have h' := rt.route_classical g' hg'
    cases g' <;> simpa [Circ.Classical, Gate.map] using h'

theorem copyPair_elem {R h w : ℕ} (rt : Router R h) :
    (Circ.ofList (copyPair (w := w) rt)).Elem := by
  have h1 : (Circ.ofList ((rt.route (q := w)).map
      (Gate.map (Sum.inl : RtW R h w rt.k → PairRtW R h w rt.k)))).Elem := by
    simpa [Circ.map_ofList] using (rt.route_elem (q := w)).map Sum.inl_injective
  have h2 : (Circ.ofList ((rt.route (q := w)).map
      (Gate.map (Sum.inr : RtW R h w rt.k → PairRtW R h w rt.k)))).Elem := by
    simpa [Circ.map_ofList] using (rt.route_elem (q := w)).map Sum.inr_injective
  simpa only [copyPair, Circ.ofList_append] using h1.seq h2

lemma two_pow_kB_le {R : ℕ} (hR : 1 ≤ R) : 2 ^ kB R ≤ R := by
  rcases Nat.eq_zero_or_pos (kB R) with h0 | hk
  · rw [h0]; simpa using hR
  · calc 2 ^ kB R ≤ kB R * 2 ^ kB R := Nat.le_mul_of_pos_left _ hk
      _ ≤ R := kB_mul_two_pow_le R

/-- Under the hypotheses of `Graded.BankD.route_pair_copy_erase`, the forward list and
its reversal each use at most `22 w R` elementary gates. Together they cost at most `44 w R`
apart from the intervening diagonal phase, with `≤ 4 w R + 10 R` qubits and `≤ 8 R` control bits. -/
theorem route_pair_copy_erase {R M h : ℕ} (hR : 1 ≤ R)
    (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m) (hb : BinsDistinct m)
    (hh : h ≤ binsOf R) (w : ℕ) :
    let rt := binRouter R h hh
    (Circ.ofList (copyPair (w := w) rt)).Elem ∧
    (copyPair (w := w) rt).length ≤ 22 * w * R ∧
    Fintype.card (PairRtW R h w rt.k) ≤ 4 * w * R + 10 * R ∧
    Fintype.card ((SwI rt.k ⊕ Fin R × Fin 3) ⊕ (SwI rt.k ⊕ Fin R × Fin 3)) ≤ 8 * R ∧
    BatchW.Tests m rt ∧
    BatchW.ancN rt.k R ≤ 9 * R ∧
    Circ.listOp (copyPair (w := w) rt).reverse * Circ.listOp (copyPair (w := w) rt) = 1 ∧
    ∀ (a : Fin M) (Φ : Bits (Fin R × Fin w) → Bits (Fin R × Fin w) → ℂ)
      {κ : Type*} (E : Matrix (Bits (PairRtW R h w rt.k)) κ ℂ),
      (∀ z k, E z k ≠ 0 → PairGood m rt a z) →
      Circ.listOp (copyPair (w := w) rt).reverse *
          mono id (fun z => Φ (fun p => z (Sum.inl (RtW.bank p.1 p.2)))
            (fun p => z (Sum.inr (RtW.bank p.1 p.2)))) *
          Circ.listOp (copyPair (w := w) rt) * E =
        mono id (fun z => Φ
          (copiedBank (BatchW.lstL m a) (fun j b => z (Sum.inl (RtW.src j b))))
          (copiedBank (BatchW.lstR m a) (fun j b => z (Sum.inr (RtW.src j b))))) * E := by
  intro rt
  have h2k : 2 ^ rt.k ≤ R := two_pow_kB_le hR
  have hk2k : rt.k * 2 ^ rt.k ≤ R := binRouter_cost R h hh
  have hhR : h ≤ R := hh.trans h2k
  refine ⟨copyPair_elem rt, ?_, ?_, ?_, tests_binRouter hh hm hb, ?_,
    Circ.listOp_reverse_mul_self _ (fun g hg => Gate.isInvol_of_classical (copyPair_classical rt g hg)), ?_⟩
  · simp only [copyPair, List.length_append, List.length_map, rt.length_route]
    have h1 : 2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R ≤ 11 * R := by omega
    calc w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) +
          w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R)
        = 2 * w * (2 * h + 6 * (rt.k * 2 ^ rt.k) + 3 * R) := by ring
      _ ≤ 2 * w * (11 * R) := Nat.mul_le_mul_left _ h1
      _ = 22 * w * R := by ring
  · have hRtW : Fintype.card (RtW R h w rt.k) =
        R * w + h * w + 2 ^ rt.k + rt.k * 2 ^ rt.k + 3 * R := by
      let e : RtW R h w rt.k ≃
          (Fin R × Fin w) ⊕ ((Fin h × Fin w) ⊕ ((Fin rt.k → Bool) ⊕ (SwI rt.k ⊕ (Fin R × Fin 3)))) :=
        { toFun := fun
            | .bank r b => .inl (r, b)
            | .src j b => .inr (.inl (j, b))
            | .mid p => .inr (.inr (.inl p))
            | .sw s => .inr (.inr (.inr (.inl s)))
            | .en r l => .inr (.inr (.inr (.inr (r, l))))
          invFun := fun
            | .inl (r, b) => .bank r b
            | .inr (.inl (j, b)) => .src j b
            | .inr (.inr (.inl p)) => .mid p
            | .inr (.inr (.inr (.inl s))) => .sw s
            | .inr (.inr (.inr (.inr (r, l)))) => .en r l
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun x => by rcases x with ⟨r, b⟩ | ⟨j, b⟩ | p | s | ⟨r, l⟩ <;> rfl }
      rw [Fintype.card_congr e]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, card_SwI]
      ring
    simp only [PairRtW, Fintype.card_sum, hRtW]
    have hhw : h * w ≤ R * w := Nat.mul_le_mul_right w hhR
    nlinarith
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_SwI]
    omega
  · unfold BatchW.ancN
    omega
  · intro a Φ κ E hE
    let fPair : Bits (PairRtW R h w rt.k) → Bits (PairRtW R h w rt.k) :=
      fun z => Sum.elim (rt.routeFn (z ∘ Sum.inl)) (rt.routeFn (z ∘ Sum.inr))
    have hActsL := Circ.ActsAs.map (Sum.inl_injective (β := RtW R h w rt.k))
      (rt.actsAs_route (q := w))
    have hActsR := Circ.ActsAs.map (Sum.inr_injective (α := RtW R h w rt.k))
      (rt.actsAs_route (q := w))
    have hActs : Circ.ActsAs (copyPair (w := w) rt) (PairGood m rt a) fPair := by
      have hActsL' : Circ.ActsAs ((rt.route (q := w)).map (Gate.map Sum.inl))
          (PairGood m rt a) (fun z => Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z) :=
        hActsL.congr (fun _ hz => hz.1) (fun _ _ => rfl)
      refine (hActsL'.append hActsR ?_).congr (fun _ hz => hz) ?_
      · intro z hz
        intro p
        change Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z (Sum.inr (RtW.mid p)) = false
        rw [Function.extend_apply' _ _ _ (by rintro ⟨x, h⟩; cases h)]
        exact hz.2.1 p
      · intro z hz
        funext v
        cases v with
        | inl x =>
          change Function.extend Sum.inr _ (Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z)
            (Sum.inl x) = rt.routeFn (z ∘ Sum.inl) x
          rw [Function.extend_apply' _ _ _ (by rintro ⟨y, h⟩; cases h),
            Sum.inl_injective.extend_apply]
        | inr x =>
          change Function.extend Sum.inr
            (rt.routeFn (Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z ∘ Sum.inr)) _
            (Sum.inr x) = rt.routeFn (z ∘ Sum.inr) x
          rw [Sum.inr_injective.extend_apply]
          have hcomp : Function.extend Sum.inl (rt.routeFn (z ∘ Sum.inl)) z ∘ Sum.inr =
              z ∘ Sum.inr := by
            funext y
            exact Function.extend_apply' _ _ _ (by rintro ⟨u, h⟩; cases h)
          rw [hcomp]
    rw [hActs.conj_diag (Circ.listOp_reverse_mul_self _ (fun g hg => Gate.isInvol_of_classical (copyPair_classical rt g hg))) _ E hE]
    apply Circ.mono_id_mul_congr E
    intro z k hzk
    have hz := hE z k hzk
    have htests := tests_binRouter hh hm hb a
    have hL : (fun p : Fin R × Fin w => fPair z (Sum.inl (RtW.bank p.1 p.2))) =
        copiedBank (BatchW.lstL m a) (fun j b => z (Sum.inl (RtW.src j b))) := by
      funext ⟨r, b⟩
      change rt.routeFn (z ∘ Sum.inl) (RtW.bank r b) = _
      rw [rt.routeFn_bank_of_zero (z ∘ Sum.inl) (BatchW.lstL m a) (hm.left_inj a) htests.1
        hz.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 r b]
      rfl
    have hR : (fun p : Fin R × Fin w => fPair z (Sum.inr (RtW.bank p.1 p.2))) =
        copiedBank (BatchW.lstR m a) (fun j b => z (Sum.inr (RtW.src j b))) := by
      funext ⟨r, b⟩
      change rt.routeFn (z ∘ Sum.inr) (RtW.bank r b) = _
      rw [rt.routeFn_bank_of_zero (z ∘ Sum.inr) (BatchW.lstR m a) (hm.right_inj a) htests.2
        hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2 r b]
      rfl
    rw [hL, hR]

/-! ### Deterministic counted polynomial-time construction of graph, orderings, router, and controls -/

/-- Lookup of edge `(a, t)` from the flat matching table `tab`. -/
def mTabR (h : ℕ) (tab : List (ℕ × ℕ)) (a t : ℕ) : Cnt (ℕ × ℕ) := do
  let idx ← mulC a h
  let pos ← addN idx t
  Gen.Bank.nthC (0, 0) tab pos

/-- Lookup of the bin neighbour rank of bank position `r` from the bin table `nb`. -/
def nbTabR (nb : List ℕ) (r _l : ℕ) : Cnt ℕ :=
  Gen.Bank.nthC 0 nb r

/-- **Deterministic counted construction for Lemma 6.2**: given parameter `q` and `(M, h)`,
computes the bank side `R`, the ordered matching table `bankTab m`, the bin router
`(kB R, bins)`, and the exact routing control settings (`ancSet m rt a`, switch settings and
link enables) for all `M` matchings. -/
def packAllC (q M h : ℕ) :
    Cnt (Option (ℕ × List (ℕ × ℕ) × ℕ × List ℕ × List (List Bool))) := do
  let r ← searchBankC q M h
  match r with
  | none => pure none
  | some (R, tab) => do
    let (k, nb) ← binRtC R
    let as ← Gen.rangeC M
    let ctrls ← mapC (fun a => ancTabR R h k (mTabR h tab) (nbTabR nb) a) as
    pure (some (R, tab, k, nb, ctrls))

/-- Exact value of `packAllC q M h` when `searchBank q M h = some ⟨R, m⟩`. -/
theorem packAllC_val {q M h : ℕ} (hM : 0 < M)
    {x : Σ R, Fin M → Fin h → Fin R × Fin R} (hx : searchBank q M h = some x) :
    let hspec := searchBank_spec hx
    let hh := h_le_binsOf hspec.1 hspec.2.1 hM
    let rt := binRouter x.1 h hh
    (packAllC q M h).val =
      some (x.1, bankTab x.2, kB x.1, (List.range x.1).map (fun p => p / binSz x.1),
        (List.finRange M).map fun a => tabE (BatchW.AncRole rt.k x.1) (BatchW.ancSet x.2 rt a)) := by
  intro hspec hh rt
  simp only [packAllC, val_bind, searchBankC_val, hx, Option.map_some, binRtC_val,
    rangeC_val', mapC_val, val_pure, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [← map_val_finRange M, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  have hmR : ∀ (a : Fin M) (t : Fin h),
      (mTabR h (bankTab x.2) a t).val = (((x.2 a t).1 : ℕ), ((x.2 a t).2 : ℕ)) := by
    intro a t
    simp only [mTabR, val_bind, mulC_val, addN_val, Gen.Bank.nthC_val]
    exact getD_bankTab x.2 a t
  have hnbR : ∀ (r : Fin x.1) (l : Fin 3),
      (nbTabR ((List.range x.1).map fun p => p / binSz x.1) r l).val = Rk.rk (rt.nbr r l) := by
    intro r l
    simp only [nbTabR, Gen.Bank.nthC_val]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2]
    simp only [Option.map_some, Option.getD_some]
    show (r : ℕ) / binSz x.1 = ((Rk.rk (binCode r) : Fin _) : ℕ)
    rw [binCode, Gen.Bank.rk_posIdx_symm]
    rfl
  exact ancTabR_val x.2 rt (mTabR h (bankTab x.2)) (nbTabR _) hmR hnbR a

/-- Polynomial bit-operation bound for `packAllC q M h` (depending only on `q`). -/
theorem packAllC_cost_poly (q : ℕ) :
    ∃ (Cdet Kdet : ℕ), ∀ M h : ℕ, 1 ≤ M → 1 ≤ h →
      (packAllC q M h).cost ≤ Cdet * (M * h + 1) ^ Kdet := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = Nat.clog 2 (2 * q + 1) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℕ, C1 = 4 * (q ^ 2 + 1) * (1200 * (2 * q + 5) ^ 6 + 1) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℕ, C2 = 16 * (2 * q + 6) ^ 2 + 4 * (q + 1) ^ 2 + 64 := ⟨_, rfl⟩
  obtain ⟨CZ, hCZ⟩ : ∃ CZ : ℕ, CZ = Nat.clog 2 C2 + 2 * c + 4 := ⟨_, rfl⟩
  obtain ⟨CW, hCW⟩ : ∃ CW : ℕ, CW = 16 * (CZ + 1) ^ 3 + 1 := ⟨_, rfl⟩
  refine ⟨(C1 + 32 + 3 * CZ + 1000000) * CW, 6 * c + 15, ?_⟩
  intro M h hM1 hh1
  set n := M * h with hn
  set N := n + 1 with hNdef
  have hn1 : 1 ≤ n := Nat.mul_le_mul hM1 hh1
  have hN2 : 2 ≤ N := by omega
  have hMle : M ≤ n := Nat.le_mul_of_pos_right _ hh1
  have hhle : h ≤ n := Nat.le_mul_of_pos_left _ hM1
  set D := Nat.log 2 n + 1 with hDdef
  set lo := ceilSqrt n with hlodef
  have hDle : D ≤ N := log_le_self_succ n
  have hlole : lo ≤ N := ceilSqrt_le_succ n
  set X := (2 * q + 1) ^ D + 2 * lo + n + 1 with hXdef
  have hXle : X ≤ (2 * q + 5) * N ^ (c + 1) := by rw [hc]; exact sizeX_le q n
  set A := 4 * X ^ 2 + 4 * (D + 1) * (q + 1) ^ 2 + 16 * N ^ 2 + 16 with hAdef
  set Z := Nat.clog 2 (A + 1) with hZdef
  have hA_lt : A < 2 ^ Z := lt_of_lt_of_le (Nat.lt_succ_self A) (Nat.le_pow_clog (by norm_num) _)
  have hCW1 : 1 ≤ CW := by rw [hCW]; omega
  have hN1pow : ∀ k : ℕ, 1 ≤ N ^ k := fun k => Nat.one_le_pow k N (by omega)
  have hmono : ∀ {a b : ℕ}, a ≤ b → N ^ a ≤ N ^ b := fun hab =>
    Nat.pow_le_pow_right (by omega) hab
  have hAle : A + 1 ≤ C2 * N ^ (2 * c + 2) := by
    have hX2 : X ^ 2 ≤ (2 * q + 5) ^ 2 * (N ^ (c + 1)) ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hXle 2
    have hNpow1 : N ^ (2 * c + 2) = (N ^ (c + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    have hN1 : 1 ≤ N ^ (2 * c + 2) := hN1pow _
    have hN2le : N ^ 2 ≤ N ^ (2 * c + 2) := hmono (by omega)
    have hD1 : D + 1 ≤ 2 * N := by omega
    have hD1' : D + 1 ≤ 2 * N ^ 2 := by
      have : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      omega
    have h4X : 4 * X ^ 2 ≤ 4 * (2 * q + 5) ^ 2 * N ^ (2 * c + 2) := by
      rw [hNpow1]; nlinarith only [hX2]
    have h4D : 4 * (D + 1) * (q + 1) ^ 2 ≤ 8 * (q + 1) ^ 2 * N ^ (2 * c + 2) := by
      have hD2 : D + 1 ≤ 2 * N ^ (2 * c + 2) := le_trans hD1' (Nat.mul_le_mul_left 2 hN2le)
      have hmul := Nat.mul_le_mul_right ((q + 1) ^ 2) (Nat.mul_le_mul_left 4 hD2)
      linarith only [hmul]
    have hqcmp : 4 * (2 * q + 5) ^ 2 + 8 * (q + 1) ^ 2 + 16 + 17 ≤ C2 := by
      rw [hC2]; nlinarith only []
    have hsum : A + 1 ≤ (4 * (2 * q + 5) ^ 2 + 8 * (q + 1) ^ 2 + 16 + 17) * N ^ (2 * c + 2) := by
      rw [hAdef]
      have h16 : 16 * N ^ 2 ≤ 16 * N ^ (2 * c + 2) := Nat.mul_le_mul_left 16 hN2le
      have h17 : 17 ≤ 17 * N ^ (2 * c + 2) := Nat.le_mul_of_pos_right 17 hN1
      linarith only [h4X, h4D, h16, h17]
    exact hsum.trans (Nat.mul_le_mul_right _ hqcmp)
  have hZle : Z ≤ CZ * N := by
    have hN_pow : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    have hC2_pow : C2 ≤ 2 ^ Nat.clog 2 C2 := Nat.le_pow_clog (by norm_num) C2
    have hle : A + 1 ≤ 2 ^ (Nat.clog 2 C2 + (2 * c + 2) * N) := by
      calc A + 1 ≤ C2 * N ^ (2 * c + 2) := hAle
        _ ≤ 2 ^ Nat.clog 2 C2 * (2 ^ N) ^ (2 * c + 2) :=
            Nat.mul_le_mul hC2_pow (Nat.pow_le_pow_left hN_pow _)
        _ = 2 ^ (Nat.clog 2 C2 + (2 * c + 2) * N) := by rw [← pow_mul, ← pow_add, mul_comm N]
    have hcl := Nat.clog_le_of_le_pow hle
    have h1 : Nat.clog 2 C2 + (2 * c + 2) * N ≤ CZ * N := by
      have hcc : Nat.clog 2 C2 ≤ Nat.clog 2 C2 * N := Nat.le_mul_of_pos_right _ (by omega)
      rw [hCZ]
      nlinarith only [hcc, hN2]
    exact hcl.trans h1
  set w := cB Z + 1 with hwdef
  have hwle : w ≤ CW * N ^ 3 := by
    have h0 : 4 * (2 * Z + 1) ^ 2 ≤ 16 * (Z + 1) ^ 3 := by
      calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * (2 * (Z + 1)) ^ 2 :=
            Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
        _ = 16 * (Z + 1) ^ 2 := by ring
        _ ≤ 16 * (Z + 1) ^ 3 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : Z + 1 ≤ (CZ + 1) * N := by nlinarith only [hZle, hN2]
    have h2 : (Z + 1) ^ 3 ≤ (CZ + 1) ^ 3 * N ^ 3 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1 3
    have h3 : 1 ≤ N ^ 3 := hN1pow 3
    have h16 := Nat.mul_le_mul_left 16 h2
    rw [hwdef, hCW, cB]
    have heq : (16 * (CZ + 1) ^ 3 + 1) * N ^ 3 = 16 * ((CZ + 1) ^ 3 * N ^ 3) + N ^ 3 := by ring
    rw [heq]
    omega
  have hV : vecZ q D Z := by unfold vecZ; omega
  have hXlt : 4 * X ^ 2 < 2 ^ Z := by omega
  have hSB := searchBankC_cost_le (q := q) (M := M) (h := h) (Z := Z) (w := w)
    le_rfl hM1 hh1 hV hXlt
  have hOps := searchOps_poly q M h
  have hSB_poly : (searchBankC q M h).cost ≤ (C1 + 32 + 3 * CZ) * CW * N ^ (6 * c + 14) := by
    have h1 : searchOps q M h ≤ C1 * N ^ (6 * c + 11) := by rw [hC1, hc]; exact hOps
    have h2 : (lo + 1) * (6 * D + 3) ≤ 20 * N ^ 2 := by
      calc (lo + 1) * (6 * D + 3) ≤ (2 * N) * (8 * N) := Nat.mul_le_mul (by omega) (by omega)
        _ = 16 * N ^ 2 := by ring
        _ ≤ 20 * N ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
    have h3 : (n + Z + 6) * 3 ≤ (12 + 3 * CZ) * N := by
      have h12 : (n + 6) * 3 ≤ 12 * N := by omega
      have hZ3 : Z * 3 ≤ 3 * CZ * N := by nlinarith only [hZle]
      have heq : (12 + 3 * CZ) * N = 12 * N + 3 * CZ * N := by ring
      omega
    have hsum : searchOps q M h + (lo + 1) * (6 * D + 3) + (n + Z + 6) * 3 ≤
        (C1 + 32 + 3 * CZ) * N ^ (6 * c + 11) := by
      have ha := hmono (show 2 ≤ 6 * c + 11 by omega)
      have hb := hmono (show 1 ≤ 6 * c + 11 by omega)
      rw [pow_one] at hb
      have h2' : 20 * N ^ 2 ≤ 20 * N ^ (6 * c + 11) := Nat.mul_le_mul_left 20 ha
      have h3' : (12 + 3 * CZ) * N ≤ (12 + 3 * CZ) * N ^ (6 * c + 11) :=
        Nat.mul_le_mul_left (12 + 3 * CZ) hb
      have heq : (C1 + 32 + 3 * CZ) * N ^ (6 * c + 11) =
          C1 * N ^ (6 * c + 11) + 20 * N ^ (6 * c + 11) + (12 + 3 * CZ) * N ^ (6 * c + 11) := by
        ring
      rw [heq]
      omega
    have hSB' : (searchBankC q M h).cost ≤
        (searchOps q M h + (lo + 1) * (6 * D + 3) + (n + Z + 6) * 3) * w := by
      have hrew : (searchOps q M h + (lo + 1) * (6 * D + 3) + (n + Z + 6) * 3) * w =
          searchOps q M h * w + (lo + 1) * (6 * D + 3) * w + (n + Z + 6) * (3 * w) := by ring
      rw [← hn, ← hlodef, ← hDdef] at hSB
      omega
    calc (searchBankC q M h).cost
        ≤ (C1 + 32 + 3 * CZ) * N ^ (6 * c + 11) * (CW * N ^ 3) :=
          hSB'.trans (Nat.mul_le_mul hsum hwle)
      _ = (C1 + 32 + 3 * CZ) * CW * N ^ (6 * c + 14) := by
          rw [show 6 * c + 14 = (6 * c + 11) + 3 by omega, pow_add]; ring
  simp only [packAllC, cost_bind, searchBankC_val]
  cases hx : searchBank q M h with
  | none =>
    simp only [Option.map_none, cost_pure, Nat.add_zero]
    change (searchBankC q M h).cost ≤ (C1 + 32 + 3 * CZ + 1000000) * CW * N ^ (6 * c + 15)
    have hpow := hmono (show 6 * c + 14 ≤ 6 * c + 15 by omega)
    have h1 := Nat.mul_le_mul_left ((C1 + 32 + 3 * CZ) * CW) hpow
    have h2 : (C1 + 32 + 3 * CZ) * CW ≤ (C1 + 32 + 3 * CZ + 1000000) * CW :=
      Nat.mul_le_mul_right CW (by omega)
    exact (hSB_poly.trans h1).trans (Nat.mul_le_mul_right _ h2)
  | some x =>
    simp only [Option.map_some, cost_bind, binRtC_val, rangeC_val', cost_pure, Nat.add_zero]
    have hspec := searchBank_spec hx
    have hR1 : 1 ≤ x.1 := by
      have hsq : Real.sqrt (n : ℝ) ≤ lo := le_ceilSqrt n
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast hn1
      have hlo1 : 1 ≤ lo := by exact_mod_cast (h1.trans hsq)
      exact hlo1.trans hspec.2.2.1
    have hRle : x.1 ≤ 2 * N := by
      have h2 := hspec.2.2.2
      rw [← hn, ← hlodef] at h2
      omega
    have hh_bins := h_le_binsOf hspec.1 hspec.2.1 (by omega)
    let rt := binRouter x.1 h hh_bins
    have h2k : 2 ^ rt.k ≤ x.1 := two_pow_kB_le hR1
    have hk2k : rt.k * 2 ^ rt.k ≤ x.1 := binRouter_cost x.1 h hh_bins
    have hklt : rt.k ≤ x.1 := by have := Nat.lt_two_pow_self (n := rt.k); omega
    have hR4Z : 4 * x.1 + 2 < 2 ^ Z := by
      have : 4 * x.1 + 2 ≤ 16 * N ^ 2 := by nlinarith only [hRle, hN2]
      omega
    have hBin := binRtC_cost_le (Z := Z) (w := w) le_rfl x.1 hR4Z
    have hRangeM : (Gen.rangeC M).cost ≤ M * cB Z := rangeC_cost_le' (by
      have : M ≤ 16 * N ^ 2 := by nlinarith only [hMle, hNdef, hN2]
      omega)
    have h2k2Z : 2 * rt.k + 2 ≤ Z := by
      have h1 : 2 ^ (2 * rt.k + 2) = 4 * (2 ^ rt.k) ^ 2 := by
        rw [pow_add, mul_comm 2 rt.k, pow_mul, mul_comm]; norm_num
      have h2 : 4 * (2 ^ rt.k) ^ 2 ≤ 16 * N ^ 2 := by
        have hsq : (2 ^ rt.k) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left (h2k.trans hRle) 2
        nlinarith only [hsq]
      have hlt : 2 ^ (2 * rt.k + 2) < 2 ^ Z := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt |>.le
    have hR3Z : 3 * x.1 + 3 < 2 ^ Z := by
      have : 3 * x.1 + 3 ≤ 16 * N ^ 2 := by nlinarith only [hRle, hN2]
      omega
    have hhZ : h + 1 < 2 ^ Z := by
      have : h + 1 ≤ 16 * N ^ 2 := by nlinarith only [hhle, hNdef, hN2]
      omega
    have hmR : ∀ (a : Fin M) (t : Fin h),
        (mTabR h (bankTab x.2) a t).val = (((x.2 a t).1 : ℕ), ((x.2 a t).2 : ℕ)) := by
      intro a t
      simp only [mTabR, val_bind, mulC_val, addN_val, Gen.Bank.nthC_val]
      exact getD_bankTab x.2 a t
    have hnbR : ∀ (r : Fin x.1) (l : Fin 3),
        (nbTabR ((List.range x.1).map fun p => p / binSz x.1) r l).val = Rk.rk (rt.nbr r l) := by
      intro r l
      simp only [nbTabR, Gen.Bank.nthC_val]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range r.2]
      simp only [Option.map_some, Option.getD_some]
      show (r : ℕ) / binSz x.1 = ((Rk.rk (binCode r) : Fin _) : ℕ)
      rw [binCode, Gen.Bank.rk_posIdx_symm]
      rfl
    have hmc : ∀ a t, a < M → t < h → (mTabR h (bankTab x.2) a t).cost ≤ 2 * w + 2 * N := by
      intro a t ha ht
      simp only [mTabR, cost_bind, mulC_cost, mulC_val, addN_cost, addN_val]
      have haZ : a < 2 ^ Z := by
        have : a < 16 * N ^ 2 := by nlinarith only [ha, hMle, hNdef, hN2]
        omega
      have hhZ' : h < 2 ^ Z := by omega
      have h1 : cN a h ≤ cB Z := cN_le_cB haZ hhZ'
      have hah : a * h < n := by
        have ha1 : a + 1 ≤ M := by omega
        nlinarith only [ha1, hh1, hn]
      have h2 : cN (a * h) t ≤ cB Z := cN_le_cB (by
        have : a * h < 16 * N ^ 2 := by nlinarith only [hah, hNdef, hN2]
        omega) (by omega)
      have h3 := Gen.Bank.nthC_cost_le (0, 0) (bankTab x.2) (a * h + t)
      have h4 : a * h + t < n := by
        have ha1 : a + 1 ≤ M := by omega
        nlinarith only [ha1, ht, hn]
      omega
    have hnc : ∀ r l, r < x.1 → l < 3 →
        (nbTabR ((List.range x.1).map fun p => p / binSz x.1) r l).cost ≤ 2 * w + 2 * N := by
      intro r l hr _
      simp only [nbTabR]
      have h1 := Gen.Bank.nthC_cost_le 0 ((List.range x.1).map fun p => p / binSz x.1) r
      omega
    have hMap := mapC_cost_le
      (fun a => ancTabR x.1 h (kB x.1) (mTabR h (bankTab x.2))
        (nbTabR ((List.range x.1).map fun p => p / binSz x.1)) a)
      (List.range M) (B := ancTabB x.1 h rt.k Z (2 * w + 2 * N))
      fun a ha => by
        rw [List.mem_range] at ha
        exact ancTabR_cost_le x.2 rt _ _ hmR hnbR hhZ h2k2Z hR3Z hmc hnc ⟨a, ha⟩
    rw [List.length_range] at hMap
    have hcb : cB Z ≤ CW * N ^ 3 := by omega
    have hN13 : N ≤ N ^ 3 := Nat.le_self_pow (by norm_num) N
    have hN3_le_CW : N ^ 3 ≤ CW * N ^ 3 := Nat.le_mul_of_pos_left _ hCW1
    have hcl : 2 * w + 2 * N ≤ 4 * (CW * N ^ 3) := by omega
    have hp1 : 2 ^ rt.k ≤ 2 * N := h2k.trans hRle
    have hkN : rt.k ≤ 2 * N := hklt.trans hRle
    have hsw : swSetB h rt.k Z (2 * w + 2 * N) (2 * w + 2 * N) ≤ 400000 * (CW * N ^ 10) := by
      unfold swSetB
      have hp2 : 2 ^ rt.k + 1 ≤ 3 * N := by omega
      have hp5 : (2 ^ rt.k + 1) ^ 5 ≤ 243 * N ^ 5 := by
        calc (2 ^ rt.k + 1) ^ 5 ≤ (3 * N) ^ 5 := Nat.pow_le_pow_left hp2 5
          _ = 243 * N ^ 5 := by ring
      have h1 : (h + 1) ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : h + 1 + cB Z + (2 * w + 2 * N + (2 * w + 2 * N)) ≤ 10 * (CW * N ^ 3) := by omega
      have hA1 : 120 * (h + 1) ^ 4 * (h + 1 + cB Z + (2 * w + 2 * N + (2 * w + 2 * N))) ≤
          1200 * (CW * N ^ 7) := by
        calc 120 * (h + 1) ^ 4 * (h + 1 + cB Z + (2 * w + 2 * N + (2 * w + 2 * N)))
            ≤ 120 * N ^ 4 * (10 * (CW * N ^ 3)) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h1) h2
          _ = 1200 * (CW * N ^ 7) := by ring
      have hA2 : rt.k * cB Z + ((2 ^ rt.k + h) * cB Z +
          h * (h + (2 * w + 2 * N) + (2 * w + 2 * N) + 2 ^ rt.k * (2 * cB Z + 2) + 1)) ≤
          30 * (CW * N ^ 6) := by
        have ha : rt.k * cB Z ≤ 2 * (CW * N ^ 4) := by
          calc rt.k * cB Z ≤ (2 * N) * (CW * N ^ 3) := Nat.mul_le_mul hkN hcb
            _ = 2 * (CW * N ^ 4) := by ring
        have hb : (2 ^ rt.k + h) * cB Z ≤ 3 * (CW * N ^ 4) := by
          calc (2 ^ rt.k + h) * cB Z ≤ (3 * N) * (CW * N ^ 3) :=
                Nat.mul_le_mul (by omega) hcb
            _ = 3 * (CW * N ^ 4) := by ring
        have hc1 : 2 ^ rt.k * (2 * cB Z + 2) ≤ 8 * (CW * N ^ 4) := by
          have h13 : 1 ≤ CW * N ^ 3 := Nat.mul_le_mul hCW1 (hN1pow 3)
          have h2cb : 2 * cB Z + 2 ≤ 4 * (CW * N ^ 3) := by omega
          calc 2 ^ rt.k * (2 * cB Z + 2) ≤ (2 * N) * (4 * (CW * N ^ 3)) :=
                Nat.mul_le_mul hp1 h2cb
            _ = 8 * (CW * N ^ 4) := by ring
        have hc2 : h + (2 * w + 2 * N) + (2 * w + 2 * N) + 2 ^ rt.k * (2 * cB Z + 2) + 1 ≤
            18 * (CW * N ^ 4) := by
          have h34 : CW * N ^ 3 ≤ CW * N ^ 4 := Nat.mul_le_mul_left CW (hmono (by omega))
          have h14 : N ≤ CW * N ^ 4 := (Nat.le_self_pow (by norm_num) N).trans
            (Nat.le_mul_of_pos_left _ hCW1)
          have h04 : 1 ≤ CW * N ^ 4 := Nat.mul_le_mul hCW1 (hN1pow 4)
          omega
        have hc : h * (h + (2 * w + 2 * N) + (2 * w + 2 * N) + 2 ^ rt.k * (2 * cB Z + 2) + 1) ≤
            18 * (CW * N ^ 5) := by
          calc _ ≤ N * (18 * (CW * N ^ 4)) := Nat.mul_le_mul (by omega) hc2
            _ = 18 * (CW * N ^ 5) := by ring
        have h46 : CW * N ^ 4 ≤ CW * N ^ 6 := Nat.mul_le_mul_left CW (hmono (by omega))
        have h56 : CW * N ^ 5 ≤ CW * N ^ 6 := Nat.mul_le_mul_left CW (hmono (by omega))
        omega
      have hA3 : 800 * 2 ^ rt.k * (2 ^ rt.k + 1) ^ 5 * (cB Z + 1) ≤
          388800 * (CW * N ^ 9) := by
        calc 800 * 2 ^ rt.k * (2 ^ rt.k + 1) ^ 5 * (cB Z + 1)
            ≤ 800 * (2 * N) * (243 * N ^ 5) * (CW * N ^ 3) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 800 hp1) hp5) hwle
          _ = 388800 * (CW * N ^ 9) := by ring
      have hA4 : rt.k * cB Z + cB Z + rt.k * 2 ^ rt.k * (cB Z + 1) ≤ 6 * (CW * N ^ 4) := by
        have h1' : rt.k * cB Z ≤ 2 * (CW * N ^ 4) := by
          calc rt.k * cB Z ≤ (2 * N) * (CW * N ^ 3) := Nat.mul_le_mul hkN hcb
            _ = 2 * (CW * N ^ 4) := by ring
        have h2' : rt.k * 2 ^ rt.k * (cB Z + 1) ≤ 2 * (CW * N ^ 4) := by
          calc rt.k * 2 ^ rt.k * (cB Z + 1) ≤ (2 * N) * (CW * N ^ 3) :=
                Nat.mul_le_mul (hk2k.trans hRle) hwle
            _ = 2 * (CW * N ^ 4) := by ring
        have h34 : CW * N ^ 3 ≤ CW * N ^ 4 := Nat.mul_le_mul_left CW (hmono (by omega))
        omega
      have h710 : CW * N ^ 7 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h610 : CW * N ^ 6 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h910 : CW * N ^ 9 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h410 : CW * N ^ 4 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      omega
    have hen : enSetB x.1 h Z (2 * w + 2 * N) (2 * w + 2 * N) ≤ 2000 * (CW * N ^ 10) := by
      unfold enSetB
      have h1 : (h + 1) ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : h + 1 + cB Z + (2 * w + 2 * N + (2 * w + 2 * N)) ≤ 10 * (CW * N ^ 3) := by omega
      have hB1 : 120 * (h + 1) ^ 4 * (h + 1 + cB Z + (2 * w + 2 * N + (2 * w + 2 * N))) ≤
          1200 * (CW * N ^ 7) := by
        calc _ ≤ 120 * N ^ 4 * (10 * (CW * N ^ 3)) := Nat.mul_le_mul (Nat.mul_le_mul_left 120 h1) h2
          _ = 1200 * (CW * N ^ 7) := by ring
      have hB2a : x.1 * cB Z + h * cB Z ≤ 3 * (CW * N ^ 4) := by
        calc x.1 * cB Z + h * cB Z = (x.1 + h) * cB Z := by ring
          _ ≤ (3 * N) * (CW * N ^ 3) := Nat.mul_le_mul (by omega) hcb
          _ = 3 * (CW * N ^ 4) := by ring
      have hB2b : x.1 * (3 * (h * (2 * w + 2 * N + 2 * cB Z + h + 1) + 1) + 4) ≤
          56 * (CW * N ^ 5) := by
        have hinner : 2 * w + 2 * N + 2 * cB Z + h + 1 ≤ 7 * (CW * N ^ 3) := by omega
        have hmul : h * (2 * w + 2 * N + 2 * cB Z + h + 1) ≤ 7 * (CW * N ^ 4) := by
          calc _ ≤ N * (7 * (CW * N ^ 3)) := Nat.mul_le_mul (by omega) hinner
            _ = 7 * (CW * N ^ 4) := by ring
        have h04 : 1 ≤ CW * N ^ 4 := Nat.mul_le_mul hCW1 (hN1pow 4)
        have hmid : 3 * (h * (2 * w + 2 * N + 2 * cB Z + h + 1) + 1) + 4 ≤ 28 * (CW * N ^ 4) := by
          omega
        calc _ ≤ (2 * N) * (28 * (CW * N ^ 4)) := Nat.mul_le_mul hRle hmid
          _ = 56 * (CW * N ^ 5) := by ring
      have hB3 : cB Z + 3 * x.1 * (cB Z + 1) ≤ 7 * (CW * N ^ 4) := by
        have h3R : 3 * x.1 * (cB Z + 1) ≤ 6 * (CW * N ^ 4) := by
          calc 3 * x.1 * (cB Z + 1) ≤ (6 * N) * (CW * N ^ 3) := Nat.mul_le_mul (by omega) hwle
            _ = 6 * (CW * N ^ 4) := by ring
        have h34 : CW * N ^ 3 ≤ CW * N ^ 4 := Nat.mul_le_mul_left CW (hmono (by omega))
        omega
      have h710 : CW * N ^ 7 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h510 : CW * N ^ 5 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h410 : CW * N ^ 4 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      omega
    have hAnc : ancTabB x.1 h rt.k Z (2 * w + 2 * N) + 1 ≤ 900000 * (CW * N ^ 10) := by
      unfold ancTabB
      have h1 : rt.k * cB Z ≤ 2 * (CW * N ^ 4) := by
        calc rt.k * cB Z ≤ (2 * N) * (CW * N ^ 3) := Nat.mul_le_mul hkN hcb
          _ = 2 * (CW * N ^ 4) := by ring
      have h2 : 2 ^ rt.k * (cB Z + 1) ≤ 2 * (CW * N ^ 4) := by
        calc 2 ^ rt.k * (cB Z + 1) ≤ (2 * N) * (CW * N ^ 3) := Nat.mul_le_mul hp1 hwle
          _ = 2 * (CW * N ^ 4) := by ring
      have h3 : 3 * (rt.k * 2 ^ rt.k) + 3 * x.1 + 2 ^ rt.k + 4 ≤ 20 * N := by omega
      have h410 : CW * N ^ 4 ≤ CW * N ^ 10 := Nat.mul_le_mul_left CW (hmono (by omega))
      have h110 : N ≤ CW * N ^ 10 := (Nat.le_self_pow (by norm_num) N).trans
        (Nat.le_mul_of_pos_left _ hCW1)
      have h010 : 1 ≤ CW * N ^ 10 := Nat.mul_le_mul hCW1 (hN1pow 10)
      omega
    have hMapN : M * (ancTabB x.1 h rt.k Z (2 * w + 2 * N) + 1) ≤ 900000 * (CW * N ^ 11) := by
      calc M * (ancTabB x.1 h rt.k Z (2 * w + 2 * N) + 1)
          ≤ N * (900000 * (CW * N ^ 10)) := Nat.mul_le_mul (by omega) hAnc
        _ = 900000 * (CW * N ^ 11) := by ring
    have hBinN : (binRtC x.1).cost ≤ 33 * (CW * N ^ 4) := by
      have : 12 * x.1 + 9 ≤ 33 * N := by omega
      calc (binRtC x.1).cost ≤ (12 * x.1 + 9) * w := hBin
        _ ≤ (33 * N) * (CW * N ^ 3) := Nat.mul_le_mul this hwle
        _ = 33 * (CW * N ^ 4) := by ring
    have hRMN : (Gen.rangeC M).cost ≤ CW * N ^ 4 := by
      calc (Gen.rangeC M).cost ≤ M * cB Z := hRangeM
        _ ≤ N * (CW * N ^ 3) := Nat.mul_le_mul (by omega) hcb
        _ = CW * N ^ 4 := by ring
    have h14 : (C1 + 32 + 3 * CZ) * CW * N ^ (6 * c + 14) ≤
        (C1 + 32 + 3 * CZ) * (CW * N ^ (6 * c + 15)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left CW (hmono (by omega)))
    have h11 : CW * N ^ 11 ≤ CW * N ^ (6 * c + 15) := Nat.mul_le_mul_left CW (hmono (by omega))
    have h4 : CW * N ^ 4 ≤ CW * N ^ (6 * c + 15) := Nat.mul_le_mul_left CW (hmono (by omega))
    change _ ≤ (C1 + 32 + 3 * CZ + 1000000) * CW * N ^ (6 * c + 15)
    have hrhs : (C1 + 32 + 3 * CZ + 1000000) * CW * N ^ (6 * c + 15) =
        (C1 + 32 + 3 * CZ) * (CW * N ^ (6 * c + 15)) + 1000000 * (CW * N ^ (6 * c + 15)) := by
      ring
    rw [hrhs]
    omega

/-! ### Full Lemma 6.2 bundled statement and proof -/

/-- **Full Lemma 6.2 (packing, coherent copy/erase routing, and deterministic polynomial-time
construction)**: for every rational `0 < θ < 1`, there exist `γ, A, Q₀ > 0`, a lattice parameter
`q ≥ 1`, and polynomial constants `C_det, K_det` depending only on `θ` such that for all `M, h`
with `Q = √(M h) ≥ Q₀` and `h ≤ Q^{1 - θ}`:

1. **Packing**: `searchBank q M h = some ⟨R, m⟩` with `Q ≤ R ≤ (1 + A Q^{-γ}) Q`, `IsBank m`
   (yielding `InducedMatchings R M h`), and `BinsDistinct m`;
2. **Coherent copy/erase routing**: for every register width `w`, the elementary classical gate
   list `copyPair (w := w) rt` and its reversal each use at most `22 w R` elementary
   operations (`44 w R` together), with at most `4 w R + 10 R` qubits and `8 R` control bits. The router passes `BatchW.Tests m rt`
   with `BatchW.ancN rt.k R ≤ 9 R`. On the stated support the list copies `h` ordered pairs into zero
   bank registers and its reversal erases them after the diagonal phase.
3. **Deterministic polynomial-time construction**: `packAllC q M h : Exec.Cnt (...)` computes the
   side `R`, the ordered matching table `bankTab m`, the bin router `(kB R, bins)`, and the exact
   routing control settings `ancSet m rt a` for all `M` matchings in at most
   `C_det (M h + 1)^{K_det}` counted bit operations. -/
def PackingFullStatement : Prop :=
  ∀ θ : ℚ, 0 < θ → θ < 1 →
    ∃ (q Cdet Kdet : ℕ) (γ A Q₀ : ℝ),
      1 ≤ q ∧ 0 < γ ∧ 0 < A ∧
      ∀ M h : ℕ, Q₀ ≤ Real.sqrt ((M : ℝ) * h) →
        (h : ℝ) ≤ Real.sqrt ((M : ℝ) * h) ^ (1 - (θ : ℝ)) →
        0 < M ∧ 0 < h ∧
        ∃ (x : Σ R, Fin M → Fin h → Fin R × Fin R)
          (hx : searchBank q M h = some x),
          Real.sqrt ((M : ℝ) * h) ≤ x.1 ∧
          (x.1 : ℝ) ≤ (1 + A * Real.sqrt ((M : ℝ) * h) ^ (-γ)) * Real.sqrt ((M : ℝ) * h) ∧
          IsBank x.2 ∧ BinsDistinct x.2 ∧ Nonempty (InducedMatchings x.1 M h) ∧
          (∀ (hh : h ≤ binsOf x.1) (w : ℕ),
            let rt := binRouter x.1 h hh
            (Circ.ofList (copyPair (w := w) rt)).Elem ∧
            (copyPair (w := w) rt).length ≤ 22 * w * x.1 ∧
            Fintype.card (PairRtW x.1 h w rt.k) ≤ 4 * w * x.1 + 10 * x.1 ∧
            Fintype.card ((SwI rt.k ⊕ Fin x.1 × Fin 3) ⊕ (SwI rt.k ⊕ Fin x.1 × Fin 3)) ≤
              8 * x.1 ∧
            BatchW.Tests x.2 rt ∧
            BatchW.ancN rt.k x.1 ≤ 9 * x.1 ∧
            Circ.listOp (copyPair (w := w) rt).reverse *
              Circ.listOp (copyPair (w := w) rt) = 1 ∧
            ∀ (a : Fin M) (Φ : Bits (Fin x.1 × Fin w) → Bits (Fin x.1 × Fin w) → ℂ)
              {κ : Type*} (E : Matrix (Bits (PairRtW x.1 h w rt.k)) κ ℂ),
              (∀ z k, E z k ≠ 0 → PairGood x.2 rt a z) →
              Circ.listOp (copyPair (w := w) rt).reverse *
                  mono id (fun z => Φ (fun p => z (Sum.inl (RtW.bank p.1 p.2)))
                    (fun p => z (Sum.inr (RtW.bank p.1 p.2)))) *
                  Circ.listOp (copyPair (w := w) rt) * E =
                mono id (fun z => Φ
                  (copiedBank (BatchW.lstL x.2 a) (fun j b => z (Sum.inl (RtW.src j b))))
                  (copiedBank (BatchW.lstR x.2 a) (fun j b => z (Sum.inr (RtW.src j b))))) * E) ∧
          (∀ (hh : h ≤ binsOf x.1),
            let rt := binRouter x.1 h hh
            (packAllC q M h).val =
              some (x.1, bankTab x.2, kB x.1, (List.range x.1).map (fun p => p / binSz x.1),
                (List.finRange M).map fun a =>
                  tabE (BatchW.AncRole rt.k x.1) (BatchW.ancSet x.2 rt a)) ∧
            (packAllC q M h).cost ≤ Cdet * (M * h + 1) ^ Kdet)

/-- **Unconditional proof of full Lemma 6.2 (`PackingFullStatement`).** -/
theorem packingFullStatement : PackingFullStatement := by
  intro θ hθ0 hθ1
  have hθ0' : (0 : ℝ) < θ := by exact_mod_cast hθ0
  have hθ1' : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  obtain ⟨q, Q₀, γ, A, hq, hγ, hA, hparams⟩ := params_sharp_log (θ : ℝ) hθ0' hθ1'
  obtain ⟨Cdet, Kdet, hcost⟩ := packAllC_cost_poly q
  -- Raise threshold so `Q ≥ 1` and `A * Q^{-γ} ≤ 1` (ensuring `R ≤ 2 * ceilSqrt (M * h)`)
  let Q₁ : ℝ := max (max Q₀ 1) ((A + 1) ^ (1 / γ))
  refine ⟨q, Cdet, Kdet, γ, A, Q₁, hq, hγ, hA, fun M h hQ hhQ => ?_⟩
  have hQ0 : Q₀ ≤ Real.sqrt ((M : ℝ) * h) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ1 : 1 ≤ Real.sqrt ((M : ℝ) * h) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQA : (A + 1) ^ (1 / γ) ≤ Real.sqrt ((M : ℝ) * h) :=
    le_trans (le_max_right _ _) hQ
  have hMh : (1 : ℝ) ≤ (M : ℝ) * h := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) * h by positivity),
      Real.sqrt_nonneg ((M : ℝ) * h)]
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hMh; linarith
  have hh0 : 0 < h := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, mul_zero] at hMh; linarith
  obtain ⟨d, R, T, hd1, hdlog, hT0, hTq, hR2, hQR, hRhi, -, hH1, hH2⟩ :=
    hparams M h hM hh0 hQ0 (Bank.log_cond_of_le hM hh0 hhQ)
  -- Show `A * Q^{-γ} ≤ 1`, hence `R ≤ 2 * ceilSqrt (M * h)`
  set Q := Real.sqrt ((M : ℝ) * h) with hQdef
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hAQ : A * Q ^ (-γ) ≤ 1 := by
    have hpow : A + 1 ≤ Q ^ γ := by
      have h1 := Real.rpow_le_rpow (by positivity) hQA hγ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
      exact h1
    have hQgpos : 0 < Q ^ γ := Real.rpow_pos_of_pos hQpos γ
    rw [Real.rpow_neg hQpos.le, mul_inv_le_iff₀ hQgpos]
    linarith
  have hR_le_2Q : (R : ℝ) ≤ 2 * Q := by
    have : (1 + A * Q ^ (-γ)) * Q ≤ 2 * Q := by nlinarith
    exact hRhi.trans this
  have hR_ceil_lo : ceilSqrt (M * h) ≤ R := by
    apply ceilSqrt_le_of
    rw [Nat.cast_mul]; exact hQR
  have hR_ceil_hi : R ≤ 2 * ceilSqrt (M * h) := by
    have hle : Q ≤ (ceilSqrt (M * h) : ℝ) := by
      have := le_ceilSqrt (M * h)
      rwa [Nat.cast_mul] at this
    have h2 : (R : ℝ) ≤ (2 * ceilSqrt (M * h) : ℕ) := by
      push_cast; linarith
    exact_mod_cast h2
  obtain ⟨x, hx, hxle⟩ := searchBank_le hh0 hd1 hdlog hT0 hTq hR_ceil_lo hR_ceil_hi hH1 hH2
  have hspec := searchBank_spec hx
  have hxQR : Q ≤ (x.1 : ℝ) := by
    have hle : Q ≤ (ceilSqrt (M * h) : ℝ) := by
      have := le_ceilSqrt (M * h)
      rwa [Nat.cast_mul] at this
    exact hle.trans (by exact_mod_cast hspec.2.2.1)
  have hxRhi : (x.1 : ℝ) ≤ (1 + A * Q ^ (-γ)) * Q :=
    (show (x.1 : ℝ) ≤ R by exact_mod_cast hxle).trans hRhi
  have hx1 : 1 ≤ x.1 := by
    have : (1 : ℝ) ≤ x.1 := hQ1.trans hxQR
    exact_mod_cast this
  refine ⟨hM, hh0, x, hx, hxQR, hxRhi, hspec.1, hspec.2.1, ⟨hspec.1.toInduced⟩,
    fun hh w => route_pair_copy_erase hx1 x.2 hspec.1 hspec.2.1 hh w,
    fun hh => ⟨?_, hcost M h hM hh0⟩⟩
  have hval := packAllC_val hM hx
  convert hval using 2

/-- `PackingFullStatement` implies `PackingStatement`. -/
theorem packingStatement_of_full (h : PackingFullStatement) : PackingStatement := by
  intro θ hθ0 hθ1
  obtain ⟨q, Cdet, Kdet, γ, A, Q₀, -, hγ, -, hfull⟩ := h θ hθ0 hθ1
  refine ⟨γ, A, Q₀, hγ, fun M h hQ hhQ => ?_⟩
  obtain ⟨-, -, x, -, hQR, hRhi, -, -, hInd, -, -⟩ := hfull M h hQ hhQ
  exact ⟨x.1, hQR, hRhi, hInd⟩

end BankD

end Graded
