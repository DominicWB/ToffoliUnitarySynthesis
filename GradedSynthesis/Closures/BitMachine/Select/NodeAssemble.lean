import GradedSynthesis.Closures.BitMachine.Select.DfsLin
import GradedSynthesis.Closures.BitMachine.Select.ExtRead
import GradedSynthesis.Closures.BitMachine.Select.Weights
import GradedSynthesis.Closures.BitMachine.Select.SwapPend
import GradedSynthesis.Closures.BitMachine.Select.WalshWrap
import GradedSynthesis.Closures.BitMachine.Select.BankChoice
import GradedSynthesis.Closures.BitMachine.Select.TsSwap
import GradedSynthesis.Closures.BitMachine.Select.ColPrep
import GradedSynthesis.Closures.BitMachine.Select.ColourCore
import GradedSynthesis.Closures.BitMachine.Select.ElemLevel

/-!
# Once-per-invocation indicator split, colour-gadget bridges, and four-scale node assembly

* `gSplitAdj`: once-per-invocation elementary indicator update from retained combined indicators
  `gIn` and read-only `adj` into `gAdj` (`2^Lr * 2^Lin` Toffolis, `3 * 2^Lr * 2^Lin` gates),
  reused across both Walsh external reads and all `3 * s_j` slot calls, then uncomputed once.
* `prepLG_spec`, `colQG_spec`, `chMdG_spec`: direct 1-to-1 instantiations of `PrepSpec`,
  `ColQSpec`, and `ChMdSpec` from `prepLG`, `colQG`, and `chMdG`.
* `NodeWires`, `nodeScrN`, `nodeAssemble`: four-scale node assembly matching
  `liftOp (Round.eN4 h) (Prog.nodeG4 ...)` = `Round.decU hl (h + 1)`, directly `Circ.Elem`
  with coefficient `1` on every slot call, exact `teleWeights (3 * 2 ^ hcL l h * mCall)`
  record theorem `records_nodeAssemble`, and explicit linear resource bounds
  `counts_nodeAssemble`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Prop21

open Prog Node Logical Colour Parity

/-! ### Part 1: Once-per-invocation indicator split `gSplitAdj` -/

section GSplitAdj

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Lr Lin : ℕ}

/-- Wire disjointness assumptions for `gSplitAdj`. -/
structure GSplitDisj (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) : Prop where
  hgAdj : Function.Injective gAdj
  hgIn_adj : ∀ p, gIn p ≠ adj
  hgIn_gAdj : ∀ p q, gIn p ≠ gAdj q
  hadj_gAdj : ∀ q, adj ≠ gAdj q

/-- Three elementary gates splitting one combined indicator `gIn (r, a)` by `adj` into
`gAdj (r, Fin.snoc a true)` and `gAdj (r, Fin.snoc a false)`. -/
def gSplitPair (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι)
    (p : Bits (Fin Lr) × Bits (Fin Lin)) : List (Gate ι) :=
  [Gate.toffoli (gIn p) adj (gAdj (p.1, Fin.snoc p.2 true)),
   Gate.cnot (gIn p) (gAdj (p.1, Fin.snoc p.2 false)),
   Gate.cnot (gAdj (p.1, Fin.snoc p.2 true)) (gAdj (p.1, Fin.snoc p.2 false))]

/-- **Once-per-invocation indicator split `gSplitAdj`**: updates retained `gIn` with read-only
`adj` into `gAdj` using `2^Lr * 2^Lin` Toffoli gates and `3 * 2^Lr * 2^Lin` elementary gates. -/
def gSplitAdj (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) : List (Gate ι) :=
  (allBits Lr ×ˢ allBits Lin).flatMap (gSplitPair gIn adj gAdj)

private lemma snoc_ne_of_bool_ne (a : Bits (Fin Lin)) :
    (Fin.snoc a true : Bits (Fin (Lin + 1))) ≠ Fin.snoc a false := by
  intro h
  have := congrFun h (Fin.last Lin)
  simp at this

private lemma snoc_pair_ne {p q : Bits (Fin Lr) × Bits (Fin Lin)} (hpq : p ≠ q)
    (b₁ b₂ : Bool) :
    ((p.1, Fin.snoc p.2 b₁) : Bits (Fin Lr) × Bits (Fin (Lin + 1))) ≠
      (q.1, Fin.snoc q.2 b₂) := by
  intro h
  apply hpq
  have h1 : p.1 = q.1 := (Prod.mk.inj h).1
  have h2 : p.2 = q.2 := by
    have hs := (Prod.mk.inj h).2
    funext i
    have hi := congrFun hs i.castSucc
    simpa only [Fin.snoc_castSucc] using hi
  exact Prod.ext h1 h2

lemma gSplitAdj_classical (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    ∀ g ∈ gSplitAdj gIn adj gAdj, Circ.Classical g := by
  intro g hg
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  simp only [gSplitPair, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> trivial

lemma gSplitAdj_elem {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj) :
    ∀ g ∈ gSplitAdj gIn adj gAdj, g.Elem := by
  intro g hg
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  simp only [gSplitPair, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨hD.hgIn_adj p, hD.hgIn_gAdj p _, hD.hadj_gAdj _⟩
  · exact hD.hgIn_gAdj p _
  · intro heq
    exact snoc_ne_of_bool_ne p.2 (congrArg Prod.snd (hD.hgAdj heq))

lemma gSplitAdj_frame (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    Circ.Frame (gSplitAdj gIn adj gAdj)
      (fun v => (∃ p, gIn p = v) ∨ v = adj ∨ (∃ q, gAdj q = v)) := by
  intro g hg v hv
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  simp only [gSplitPair, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
  · rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · rcases hv with rfl | rfl
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · rcases hv with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl⟩)

lemma gSplitAdj_notTarget (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) {v : ι} (hv : ∀ q, gAdj q ≠ v) :
    ∀ g ∈ gSplitAdj gIn adj gAdj, Gate.NotTarget v g := by
  intro g hg
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hg
  simp only [gSplitPair, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact hv _

private lemma length_list_sprod {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁ ×ˢ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [SProd.sprod, List.product]
  | cons x xs ih =>
    change (l₂.map (Prod.mk x) ++ (xs ×ˢ l₂)).length = (xs.length + 1) * l₂.length
    rw [List.length_append, List.length_map, ih, Nat.add_one_mul, Nat.add_comm]

private lemma length_allBits_prod (a b : ℕ) : (allBits a ×ˢ allBits b).length = 2 ^ a * 2 ^ b := by
  rw [length_list_sprod, length_allBits, length_allBits]

lemma tof_gSplitAdj (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    ((gSplitAdj gIn adj gAdj).map Gate.tof).sum = 2 ^ Lr * 2 ^ Lin := by
  unfold gSplitAdj
  rw [Circ.sum_map_flatMap]
  have h1 : ∀ p, ((gSplitPair gIn adj gAdj p).map Gate.tof).sum = 1 := fun p => rfl
  simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one, length_allBits_prod]

theorem tof_gSplitAdj_le (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    ((gSplitAdj gIn adj gAdj).map Gate.tof).sum ≤ 2 ^ Lr * 2 ^ Lin :=
  (tof_gSplitAdj gIn adj gAdj).le

lemma length_gSplitAdj (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    (gSplitAdj gIn adj gAdj).length = 3 * (2 ^ Lr * 2 ^ Lin) := by
  unfold gSplitAdj
  rw [List.length_flatMap]
  have h1 : ∀ p, (gSplitPair gIn adj gAdj p).length = 3 := fun p => rfl
  simp only [h1, List.map_const', List.sum_replicate, smul_eq_mul, length_allBits_prod, mul_comm]

theorem length_gSplitAdj_le (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    (gSplitAdj gIn adj gAdj).length ≤ 3 * 2 ^ Lr * 2 ^ Lin := by
  rw [length_gSplitAdj, Nat.mul_assoc]

private lemma listFn_gSplitPair {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj)
    (p : Bits (Fin Lr) × Bits (Fin Lin)) (z : Bits ι)
    (ht : z (gAdj (p.1, Fin.snoc p.2 true)) = false)
    (hf : z (gAdj (p.1, Fin.snoc p.2 false)) = false) :
    Circ.listFn (gSplitPair gIn adj gAdj p) z (gAdj (p.1, Fin.snoc p.2 true)) =
      (z (gIn p) && z adj) ∧
    Circ.listFn (gSplitPair gIn adj gAdj p) z (gAdj (p.1, Fin.snoc p.2 false)) =
      (z (gIn p) && !z adj) ∧
    ∀ v, gAdj (p.1, Fin.snoc p.2 true) ≠ v → gAdj (p.1, Fin.snoc p.2 false) ≠ v →
      Circ.listFn (gSplitPair gIn adj gAdj p) z v = z v := by
  set wT := gAdj (p.1, Fin.snoc p.2 true) with hwT
  set wF := gAdj (p.1, Fin.snoc p.2 false) with hwF
  have hTF : wT ≠ wF := fun heq => snoc_ne_of_bool_ne p.2 (congrArg Prod.snd (hD.hgAdj heq))
  have h1 : gIn p ≠ wT := hD.hgIn_gAdj p _
  have h2 : adj ≠ wT := hD.hadj_gAdj _
  have h3 : gIn p ≠ wF := hD.hgIn_gAdj p _
  have hstep : ∀ v, Circ.listFn (gSplitPair gIn adj gAdj p) z v =
      cnotFun wT wF (cnotFun (gIn p) wF (tofFun (gIn p) adj wT z)) v := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep, Node.cnotFun_apply wT wF hTF, if_neg hTF,
      Node.cnotFun_apply (gIn p) wF h3, if_neg hTF,
      Node.tofFun_apply (gIn p) adj wT h1 h2, if_pos rfl, ht, Bool.false_xor]
  · simp only [hstep, Node.cnotFun_apply wT wF hTF, Node.cnotFun_apply (gIn p) wF h3,
      Node.tofFun_apply (gIn p) adj wT h1 h2, if_pos rfl, if_neg hTF, if_neg hTF.symm,
      if_neg h1, if_neg h2, if_neg h3, ht, hf, Bool.false_xor]
    cases z (gIn p) <;> cases z adj <;> rfl
  · intro v hvT hvF
    rw [hstep, Node.cnotFun_apply wT wF hTF, if_neg hvF.symm,
      Node.cnotFun_apply (gIn p) wF h3, if_neg hvF.symm,
      Node.tofFun_apply (gIn p) adj wT h1 h2, if_neg hvT.symm]

private lemma listFn_gSplit_list {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj) :
    ∀ (L : List (Bits (Fin Lr) × Bits (Fin Lin))), L.Nodup →
      ∀ z : Bits ι,
        (∀ p ∈ L, z (gAdj (p.1, Fin.snoc p.2 true)) = false ∧
          z (gAdj (p.1, Fin.snoc p.2 false)) = false) →
        (∀ v, (∀ p ∈ L, gAdj (p.1, Fin.snoc p.2 true) ≠ v ∧
            gAdj (p.1, Fin.snoc p.2 false) ≠ v) →
          Circ.listFn (L.flatMap (gSplitPair gIn adj gAdj)) z v = z v) ∧
        (∀ p ∈ L,
          Circ.listFn (L.flatMap (gSplitPair gIn adj gAdj)) z
            (gAdj (p.1, Fin.snoc p.2 true)) = (z (gIn p) && z adj) ∧
          Circ.listFn (L.flatMap (gSplitPair gIn adj gAdj)) z
            (gAdj (p.1, Fin.snoc p.2 false)) = (z (gIn p) && !z adj))
  | [], _, z, _ => ⟨fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩
  | p :: L, hnd, z, hz => by
    obtain ⟨hpL, hLnd⟩ := List.nodup_cons.1 hnd
    have hzp := hz p List.mem_cons_self
    obtain ⟨hpT, hpF, hpOff⟩ := listFn_gSplitPair hD p z hzp.1 hzp.2
    set z1 := Circ.listFn (gSplitPair gIn adj gAdj p) z with hz1_def
    have hz1_clean : ∀ q ∈ L, z1 (gAdj (q.1, Fin.snoc q.2 true)) = false ∧
        z1 (gAdj (q.1, Fin.snoc q.2 false)) = false := by
      intro q hq
      have hqp : p ≠ q := fun h => hpL (h ▸ hq)
      have hzq := hz q (List.mem_cons_of_mem _ hq)
      refine ⟨?_, ?_⟩
      · rw [hpOff _ (fun h => snoc_pair_ne hqp true true (hD.hgAdj h))
          (fun h => snoc_pair_ne hqp false true (hD.hgAdj h)), hzq.1]
      · rw [hpOff _ (fun h => snoc_pair_ne hqp true false (hD.hgAdj h))
          (fun h => snoc_pair_ne hqp false false (hD.hgAdj h)), hzq.2]
    obtain ⟨ihOff, ihMem⟩ := listFn_gSplit_list hD L hLnd z1 hz1_clean
    rw [List.flatMap_cons]
    simp only [Circ.listFn_append, Function.comp_apply, ← hz1_def]
    refine ⟨fun v hv => ?_, fun q hq => ?_⟩
    · rw [ihOff v (fun q hq => hv q (List.mem_cons_of_mem _ hq)),
        hpOff v (hv p List.mem_cons_self).1 (hv p List.mem_cons_self).2]
    · rcases List.mem_cons.1 hq with rfl | hq
      · refine ⟨?_, ?_⟩
        · rw [ihOff _ (fun r hr =>
            ⟨fun h => snoc_pair_ne (fun (he : r = q) => hpL (he ▸ hr)) true true (hD.hgAdj h),
             fun h => snoc_pair_ne (fun (he : r = q) => hpL (he ▸ hr)) false true (hD.hgAdj h)⟩),
            hpT]
        · rw [ihOff _ (fun r hr =>
            ⟨fun h => snoc_pair_ne (fun (he : r = q) => hpL (he ▸ hr)) true false (hD.hgAdj h),
             fun h => snoc_pair_ne (fun (he : r = q) => hpL (he ▸ hr)) false false (hD.hgAdj h)⟩),
            hpF]
      · have hgIn : z1 (gIn q) = z (gIn q) :=
          hpOff _ (Ne.symm (hD.hgIn_gAdj q _)) (Ne.symm (hD.hgIn_gAdj q _))
        have hadj : z1 adj = z adj :=
          hpOff _ (Ne.symm (hD.hadj_gAdj _)) (Ne.symm (hD.hadj_gAdj _))
        obtain ⟨hT, hF⟩ := ihMem q hq
        rw [hT, hF, hgIn, hadj]
        exact ⟨rfl, rfl⟩

/-- **Exact basis map of `gSplitAdj`** on clean `gAdj`. -/
theorem listFn_gSplitAdj {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj)
    (z : Bits ι) (hg0 : ∀ q, z (gAdj q) = false) :
    (∀ r a', Circ.listFn (gSplitAdj gIn adj gAdj) z (gAdj (r, a')) =
      (z (gIn (r, Fin.init a')) && (a' (Fin.last Lin) == z adj))) ∧
    (∀ v, (∀ q, gAdj q ≠ v) → Circ.listFn (gSplitAdj gIn adj gAdj) z v = z v) := by
  have hnd : (allBits Lr ×ˢ allBits Lin).Nodup :=
    (nodup_allBits Lr).product (nodup_allBits Lin)
  obtain ⟨hOff, hMem⟩ := listFn_gSplit_list hD (allBits Lr ×ˢ allBits Lin) hnd z
    (fun _ _ => ⟨hg0 _, hg0 _⟩)
  refine ⟨fun r a' => ?_, fun v hv => hOff v (fun _ _ => ⟨hv _, hv _⟩)⟩
  have hmem : (r, Fin.init a') ∈ allBits Lr ×ˢ allBits Lin :=
    List.mem_product.2 ⟨mem_allBits Lr r, mem_allBits Lin (Fin.init a')⟩
  obtain ⟨hT, hF⟩ := hMem (r, Fin.init a') hmem
  have ha' : Fin.snoc (Fin.init a') (a' (Fin.last Lin)) = a' := Fin.snoc_init_self a'
  cases hb : a' (Fin.last Lin)
  · rw [hb] at ha'
    rw [← ha']
    simpa only [gSplitAdj, Fin.init_snoc, Bool.false_beq] using hF
  · rw [hb] at ha'
    rw [← ha']
    simpa only [gSplitAdj, Fin.init_snoc, Bool.true_beq] using hT

/-- `gSplitAdj` transforms retained `GoodG labR labIn gIn` and clean `gAdj` into
`GoodG labR (Fin.snoc labIn adj) gAdj`. -/
theorem listFn_gSplitAdj_goodG {labR : Fin Lr → ι} {labIn : Fin Lin → ι}
    {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj)
    (hR : ∀ i q, labR i ≠ gAdj q) (hIn : ∀ k q, labIn k ≠ gAdj q)
    (z : Bits ι) (hg : GoodG labR labIn gIn z) (hg0 : ∀ q, z (gAdj q) = false) :
    GoodG labR (Fin.snoc labIn adj) gAdj (Circ.listFn (gSplitAdj gIn adj gAdj) z) := by
  obtain ⟨h1, h2⟩ := listFn_gSplitAdj hD z hg0
  have hR' : Circ.listFn (gSplitAdj gIn adj gAdj) z ∘ labR = z ∘ labR :=
    funext fun i => h2 (labR i) (fun q h => hR i q h.symm)
  have hIn' : Circ.listFn (gSplitAdj gIn adj gAdj) z ∘ Fin.snoc labIn adj =
      Fin.snoc (z ∘ labIn) (z adj) := by
    funext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Function.comp_apply, Fin.snoc_last]
      exact h2 adj (fun q h => hD.hadj_gAdj q h.symm)
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
      exact h2 (labIn j) (fun q h => hIn j q h.symm)
  intro r a'
  rw [h1 r a', hg r (Fin.init a'), hR', hIn']
  have hiff : (z ∘ labR = r ∧ Fin.snoc (z ∘ labIn) (z adj) = a') ↔
      (z ∘ labR = r ∧ z ∘ labIn = Fin.init a') ∧ a' (Fin.last Lin) = z adj := by
    constructor
    · rintro ⟨hr, ha⟩
      refine ⟨⟨hr, ?_⟩, ?_⟩
      · funext j
        have := congrFun ha j.castSucc
        simpa only [Fin.snoc_castSucc, Fin.init] using this
      · have := congrFun ha (Fin.last Lin)
        simpa only [Fin.snoc_last] using this.symm
    · rintro ⟨⟨hr, hinit⟩, hlast⟩
      refine ⟨hr, ?_⟩
      rw [← Fin.snoc_init_self a', hinit, hlast]
  cases h : decide (z ∘ labR = r ∧ z ∘ labIn = Fin.init a') <;>
    cases hb : (a' (Fin.last Lin) == z adj)
  · simp only [Bool.false_and]
    symm; rw [decide_eq_false_iff_not, hiff]
    intro ⟨hc, _⟩; simp [hc] at h
  · simp only [Bool.false_and]
    symm; rw [decide_eq_false_iff_not, hiff]
    intro ⟨hc, _⟩; simp [hc] at h
  · simp only [Bool.and_false]
    symm; rw [decide_eq_false_iff_not, hiff]
    intro ⟨_, hl⟩; simp [hl] at hb
  · simp only [Bool.and_true]
    symm; rw [decide_eq_true_eq, hiff]
    exact ⟨of_decide_eq_true h, beq_iff_eq.1 hb⟩

/-- Reversing `gSplitAdj` restores `gAdj` to `false` and preserves all other wires. -/
theorem listFn_gSplitAdj_rev {gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι} {adj : ι}
    {gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι} (hD : GSplitDisj gIn adj gAdj)
    (z : Bits ι)
    (hg : ∀ r a', z (gAdj (r, a')) = (z (gIn (r, Fin.init a')) && (a' (Fin.last Lin) == z adj))) :
    (∀ q, Circ.listFn (gSplitAdj gIn adj gAdj).reverse z (gAdj q) = false) ∧
    (∀ v, (∀ q, gAdj q ≠ v) → Circ.listFn (gSplitAdj gIn adj gAdj).reverse z v = z v) := by
  let z0 : Bits ι := fun v => if ∃ q, gAdj q = v then false else z v
  have hz0_g : ∀ q, z0 (gAdj q) = false := fun q => by simp [z0]
  have hz0_off : ∀ v, (∀ q, gAdj q ≠ v) → z0 v = z v := fun v hv => by
    simp only [z0]
    rw [if_neg (not_exists.2 fun q => hv q)]
  have hfwd : Circ.listFn (gSplitAdj gIn adj gAdj) z0 = z := by
    obtain ⟨h1, h2⟩ := listFn_gSplitAdj hD z0 hz0_g
    funext v
    by_cases hv : ∃ q, gAdj q = v
    · obtain ⟨⟨r, a'⟩, rfl⟩ := hv
      rw [h1 r a', hz0_off (gIn _) (fun q h => hD.hgIn_gAdj _ q h.symm),
        hz0_off adj (fun q h => hD.hadj_gAdj q h.symm), ← hg r a']
    · rw [h2 v (fun q h => hv ⟨q, h⟩), hz0_off v (fun q h => hv ⟨q, h⟩)]
  have hrev : Circ.listFn (gSplitAdj gIn adj gAdj).reverse z = z0 := by
    rw [← hfwd, Circ.listFn_reverse_apply]
  rw [hrev]
  exact ⟨hz0_g, hz0_off⟩

lemma listOp_gSplitAdj_rev_mul (gIn : Bits (Fin Lr) × Bits (Fin Lin) → ι) (adj : ι)
    (gAdj : Bits (Fin Lr) × Bits (Fin (Lin + 1)) → ι) :
    Circ.listOp (gSplitAdj gIn adj gAdj).reverse * Circ.listOp (gSplitAdj gIn adj gAdj) = 1 := by
  rw [Circ.listOp_classical _ (Circ.classical_reverse (gSplitAdj_classical gIn adj gAdj)),
    Circ.listOp_classical _ (gSplitAdj_classical gIn adj gAdj), mono_mul_mono]
  have hfn : Circ.listFn (gSplitAdj gIn adj gAdj).reverse ∘ Circ.listFn (gSplitAdj gIn adj gAdj) =
      id := funext fun z => Circ.listFn_reverse_apply _ z
  rw [hfn]
  simpa only [mul_one] using (mono_id_one (α := Bits ι))

end GSplitAdj

/-! ### Part 2: 1-to-1 bridges from `ColPrep` into `ColourCore` (`PrepSpec`, `ColQSpec`, `ChMdSpec`) -/

section ColPrepBridges

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Fintype CD] [DecidableEq CD]

/-- Coherent colour preparation `prepLG` instantiated on a `ColWires` placement. -/
def colPrepW (W : ColWires ι h j CW CD (ColAnc h)) (cA : Bool → Fin h → Bool) : List (Gate ι) :=
  prepLG cA W.adj (W.qX Prog.gW) (W.qX ∘ Prog.pG) (W.qX ∘ Prog.rG)
    (fun k => W.qX (Prog.pW (.inr k))) (W.qX ∘ Prog.rI)

/-- Coherent colour test `colQG` instantiated on a `ColWires` placement. -/
noncomputable def colTestW (W : ColWires ι h j CW CD (ColAnc h)) (cA : Bool → Fin h → Bool) :
    List (Gate ι) :=
  colQG cA W.adj (W.brOut 0) (W.p ∘ Sum.inl) (W.r ∘ Sum.inl) W.colOut W.colAnc

/-- Child-mode setup `chMdG` instantiated on a `ColWires` placement. -/
def colChMdW (W : ColWires ι h j CW CD (ColAnc h)) : List (Gate ι) :=
  chMdG W.colOut W.g W.chAdj W.chEn

/-- Bridge: `prepLG` satisfies `PrepSpec` on any `ColWires` placement. -/
theorem prepLG_spec (W : ColWires ι h j CW CD (ColAnc h)) (cA : Bool → Fin h → Bool) :
    PrepSpec W cA (colPrepW W cA) := by
  have hadj : ∀ x, W.adj ≠ W.qX x := fun x => W.ne_of (by simp)
  have hp : (Sum.elim (W.qX ∘ Prog.pG) (fun k => W.qX (Prog.pW (.inr k))) : Prog.FW h j → ι) =
      W.qX ∘ Prog.pW := by
    funext v; rcases v with i | k <;> rfl
  have hr : (Sum.elim (W.qX ∘ Prog.rG) (W.qX ∘ Prog.rI) : Prog.FW h j → ι) = W.qX ∘ Prog.rW := by
    funext v; rcases v with i | k <;> rfl
  have hP : PrepDisj W.adj (W.qX Prog.gW) (W.qX ∘ Prog.pG) (W.qX ∘ Prog.rG)
      (fun k => W.qX (Prog.pW (.inr k))) (W.qX ∘ Prog.rI) := by
    refine ⟨hadj Prog.gW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp]; exact W.qX_injective.comp Node.pW_injective
    · rw [hr]; exact W.qX_injective.comp Node.rW_injective
    · intro v; rw [hp]; exact hadj _
    · intro v; rw [hr]; exact hadj _
    · intro v; rw [hp]; intro heq; have := W.qX_injective heq; simp [Prog.gW, Prog.pW] at this
    · intro v; rw [hr]; intro heq; have := W.qX_injective heq; simp [Prog.gW, Prog.rW] at this
    · intro u v; rw [hp, hr]; intro heq; exact Node.pW_ne_rW u v (W.qX_injective heq)
  exact
    { elem := prepLG_elem hP
      op_eq := listOp_prepLG cA W.qX_injective hadj
      rev_op := listOp_reverse_eq_conjTranspose (prepLG_isInvol cA _ _ _ _ _ _) }

/-- Bridge: `colQG` satisfies `ColQSpec` on any `ColWires` placement. -/
theorem colQG_spec (W : ColWires ι h j CW CD (ColAnc h)) (cA : Bool → Fin h → Bool) :
    ColQSpec W cA (colTestW W cA) := by
  have hC : ColQDisj W.adj (W.brOut 0) (W.p ∘ Sum.inl) (W.r ∘ Sum.inl) W.colOut W.colAnc := by
    refine
      { adj_ne_qEn := W.ne_of (by simp)
        adj_ne_out := W.ne_of (by simp)
        qEn_ne_out := W.ne_of (by simp)
        inj_pG := fun a b hab => by have := W.inj hab; simpa using this
        inj_rG := fun a b hab => by have := W.inj hab; simpa using this
        inj_anc := fun a b hab => by have := W.inj hab; simpa using this
        adj_ne_pG := fun _ => W.ne_of (by simp)
        adj_ne_rG := fun _ => W.ne_of (by simp)
        adj_ne_anc := fun _ => W.ne_of (by simp)
        qEn_ne_pG := fun _ => W.ne_of (by simp)
        qEn_ne_rG := fun _ => W.ne_of (by simp)
        qEn_ne_anc := fun _ => W.ne_of (by simp)
        out_ne_pG := fun _ => W.ne_of (by simp)
        out_ne_rG := fun _ => W.ne_of (by simp)
        out_ne_anc := fun _ => W.ne_of (by simp)
        pG_ne_rG := fun _ _ => W.ne_of (by simp)
        pG_ne_anc := fun _ _ => W.ne_of (by simp)
        rG_ne_anc := fun _ _ => W.ne_of (by simp) }
  refine
    { elem := colQG_elem cA _ _ _ _ _ _
      classical := colQG_classical cA _ _ _ _ _ _
      frame := (colQG_frame cA _ _ _ _ _ _).mono fun w hw => ?_
      pres_off := fun z w hout hanc =>
        listFn_of_notTarget (colQG_notTarget_of_ne_out_anc hout hanc) z
      eval_clean := fun z hout hanc => listFn_colQG_clean hC z hout hanc }
  rcases hw with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))))

/-- Bridge: `chMdG` satisfies `ChMdSpec` on any `ColWires` placement. -/
theorem chMdG_spec (W : ColWires ι h j CW CD (ColAnc h)) :
    ChMdSpec W (colChMdW W) := by
  have hM : ChMdDisj W.colOut W.g W.chAdj W.chEn :=
    { ecol_ne_chEn := W.ne_of (by simp)
      g_ne_chAdj := W.ne_of (by simp)
      chAdj_ne_chEn := W.ne_of (by simp)
      ecol_ne_chAdj := W.ne_of (by simp)
      g_ne_chEn := W.ne_of (by simp) }
  refine
    { elem := chMdG_elem hM
      classical := chMdG_classical _ _ _ _
      frame := chMdG_frame _ _ _ _
      pres_off := fun z w hadj hen => by
        rw [colChMdW, listFn_chMdG_general hM z, Function.update_of_ne hadj,
          Function.update_of_ne hen]
      eval_clean := fun z hadj hen => by
        rw [colChMdW, listFn_chMdG hM z hadj hen]
        exact ⟨Function.update_self _ _ _, by
          rw [Function.update_of_ne hM.chAdj_ne_chEn.symm, Function.update_self]⟩ }

end ColPrepBridges

/-! ### Part 3: Operator-algebra helpers for four-scale node assembly -/

section NodeAlgebra

lemma length_colList_rev (k : ℕ) : (Sec2.colList k).reverse.length = 2 ^ k := by
  rw [List.length_reverse]
  have h := congrArg List.length (Sec2.colList_cval k)
  simpa using h

/-- Colour executed in time slot `τ : Fin (2 ^ Round.hcL l h)` in direction `a`. -/
def colAtSlot (l h : ℕ) (τ : Fin (2 ^ Round.hcL l h)) (a : Bool) : Fin (Round.hcL l h) → Bool :=
  Node.colAtG (Sec2.colList (Round.hcL l h)).reverse
    (Fin.cast (length_colList_rev (Round.hcL l h)).symm τ) a

/-- Exact `execOp` decomposition of `Node.nodeOpG4` for arbitrary unitary basis operators
`Vb, Wb : Op (FW h j ⊕ CD)`. -/
lemma execOp_nodeOpG4_op {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] (cs : List (Fin h → Bool))
    (U : Bits (FW h j) → Bits (FW h j) → Op (CW ⊕ CD)) (σ : Fin 4)
    (Vb Wb : Op (FW h j ⊕ CD)) (a e : Bool) :
    execOp (Node.nodeOpG4 cs U σ Vb Wb) a e =
      (if e then liftOp Prog.dN (if a then Wbᴴ else Vbᴴ) else 1) *
      (if e then (if a then (Prog.XG : Op (NW h j CW CD)) else Prog.PhG) else 1) *
      execOp (tsProd (Node.tsListG4 cs U σ)) a e *
      (if e then (if a then (Prog.PhG : Op (NW h j CW CD))ᴴ else Prog.XG) else 1) *
      (if e then liftOp Prog.dN (if a then Vb else Wb) else 1) := by
  cases e
  · simp [execOp_false]
  · cases a
    · simp [execOp_fwd, Node.nodeOpG4, Matrix.mul_assoc]
    · simp only [execOp_adj, if_true, Node.nodeOpG4]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Node.XG_conjTranspose,
        ← liftOp_conjTranspose Prog.dN_injective, Matrix.mul_assoc]

/-- Prefix time-ordered product matching `circSeqFin` step-by-step. -/
def prefixProd {α : Type*} [Monoid α] {n : ℕ} (f : Fin n → α) : ℕ → α
  | 0 => 1
  | k + 1 => if hk : k < n then f ⟨k, hk⟩ * prefixProd f k else prefixProd f k

lemma prefixProd_eq_tprod {α : Type*} [Monoid α] :
    ∀ {n : ℕ} (f : Fin n → α), prefixProd f n = Node.tprod n f
  | 0, _ => rfl
  | n + 1, f => by
    have hshift : ∀ k (hk : k ≤ n),
        prefixProd f (k + 1) = prefixProd (fun i : Fin n => f i.succ) k * f 0 := by
      intro k
      induction k with
      | zero => intro _; simp [prefixProd]
      | succ k ih =>
        intro hk
        have hlt1 : k + 1 < n + 1 := by omega
        have hlt2 : k < n := by omega
        rw [prefixProd, dif_pos hlt1, ih (by omega), prefixProd, dif_pos hlt2, mul_assoc]
        rfl
    rw [hshift n le_rfl, prefixProd_eq_tprod (fun i : Fin n => f i.succ), Node.tprod_succ]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def ketCol (z : Bits ι) : Matrix (Bits ι) Unit ℂ :=
  Matrix.of fun y _ => if y = z then 1 else 0

private lemma op_eq_of_mul_ketCol {A B : Op ι}
    (h : ∀ z : Bits ι, A * ketCol z = B * ketCol z) : A = B := by
  ext z' z
  have hz := congrFun (congrFun (h z) z') ()
  simpa only [Matrix.mul_apply, ketCol, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] using hz

private lemma comm_list_prod_right {α : Type*} [Monoid α] {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, Commute a x) → Commute a l.prod
  | [], _ => Commute.one_right a
  | x :: xs, h =>
    (h x List.mem_cons_self).mul_right
      (comm_list_prod_right fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Any `pendOne lab r Q` with `lab` disjoint from `r` is a `Colour.blk r` operator. -/
lemma pendOne_eq_blk {L w : ℕ} {lab : Fin L → ι} {r : Fin (w + w) → ι}
    (hr : Function.Injective r) (hlab : ∀ a β, lab a ≠ r β)
    (Q : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    pendOne lab r Q =
      Colour.blk r (fun z =>
        mono id (fun u => sgn (zquad (Q (z ∘ lab)) u)) *
          Circ.listOp (Circ.hReg (id : Fin (w + w) → Fin (w + w)))) := by
  have hsel : selQ lab r Q =
      Colour.blk r (fun z => mono id fun u => sgn (zquad (Q (z ∘ lab)) u)) := by
    ext z' z
    rw [selQ, mono_apply, Colour.blk_apply]
    dsimp only [id]
    by_cases hzz : z' = z
    · rw [hzz, if_pos rfl, if_pos (AgreeOff.refl r z), mono_apply]
      simp
    · rw [if_neg hzz]
      by_cases hag : AgreeOff r z' z
      · rw [if_pos hag, mono_apply]
        dsimp only [id]
        rw [if_neg]
        intro hcomp
        apply hzz
        rw [(agreeOff_iff_eq_extend hr z' z).1 hag, hcomp, extend_comp_self hr]
      · rw [if_neg hag]
  have hh : Circ.listOp (Circ.hReg r) =
      Colour.blk r (fun _ => Circ.listOp (Circ.hReg (id : Fin (w + w) → Fin (w + w)))) := by
    rw [← Colour.liftOp_eq_blk hr, ← Circ.listOp_map hr]
    congr 1
    simp [Circ.hReg, Circ.hLayer, List.map_ofFn, Function.comp_def, Gate.map]
  have hR : Colour.ReadsOff r (fun z : Bits ι =>
      mono id (fun u => sgn (zquad (Q (z ∘ lab)) u))) := by
    intro z v
    have hcomp : Function.extend r v z ∘ lab = z ∘ lab :=
      funext fun a => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => hlab a β hβ.symm)
    simp only [hcomp]
  rw [pendOne, hsel, hh, blk_mul_blk hr hR]

lemma comm_blk_pendOne {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) {A : Bits ι → Op Q}
    {L w : ℕ} {lab : Fin L → ι} {r : Fin (w + w) → ι}
    (hr : Function.Injective r) (hqr : ∀ a β, q a ≠ r β)
    (hlab_r : ∀ a β, lab a ≠ r β) (hlab_q : ∀ a b, lab a ≠ q b)
    (hA : Colour.ReadsOff r A)
    (M : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    Commute (Colour.blk q A) (pendOne lab r M) := by
  rw [pendOne_eq_blk hr hlab_r M]
  refine blk_comm_blk hq hr hqr hA fun z v => ?_
  have hcomp : Function.extend q v z ∘ lab = z ∘ lab :=
    funext fun a => Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hlab_q a b hb.symm)
  simp only [hcomp]

lemma comm_listOp_pendOne {gs : List (Gate ι)} {U : ι → Prop} (hfr : Circ.Frame gs U)
    {L w : ℕ} {lab : Fin L → ι} {r : Fin (w + w) → ι}
    (hUr : ∀ β, ¬U (r β)) (hUl : ∀ a, ¬U (lab a))
    (M : Bits (Fin L) → Matrix (Fin (w + w)) (Fin (w + w)) (ZMod 2)) :
    Commute (Circ.listOp gs) (pendOne lab r M) := by
  unfold pendOne
  have hc1 : Commute (Circ.listOp gs) (selQ lab r M) := by
    symm
    refine mono_id_comm_listOp hfr fun z z' hzz => ?_
    have hl : z ∘ lab = z' ∘ lab := funext fun a => hzz _ (hUl a)
    have hr : z ∘ r = z' ∘ r := funext fun β => hzz _ (hUr β)
    simp only [hl, hr]
  have hc2 : Commute (Circ.listOp gs) (Circ.listOp (Circ.hReg r)) :=
    listOp_comm_of_disjoint hfr (frame_hReg r) fun _ hu ⟨β, hβ⟩ => hUr β (hβ ▸ hu)
  exact hc1.mul_right hc2

/-- Commutation of a classical gate list off `range q` with `Colour.blk q A` when `A` is
invariant under `Circ.listFn gs` (allowing `gs` to read wires read by `A`, as long as it does
not modify them). -/
lemma comm_classical_blk {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    {A : Bits ι → Op Q} {gs : List (Gate ι)}
    (hcl : ∀ g ∈ gs, Circ.Classical g)
    (hfr : Circ.Frame gs (fun v => ∀ a, q a ≠ v))
    (hA : ∀ z, A (Circ.listFn gs z) = A z) :
    Commute (Circ.listOp gs) (Colour.blk q A) := by
  have hrev_fwd : ∀ y, Circ.listFn gs (Circ.listFn gs.reverse y) = y := fun y => by
    have := Circ.listFn_reverse_apply gs.reverse y
    rwa [List.reverse_reverse] at this
  let e : Bits ι ≃ Bits ι := ⟨Circ.listFn gs, Circ.listFn gs.reverse,
    Circ.listFn_reverse_apply gs, hrev_fwd⟩
  have hcomp_q : ∀ y, Circ.listFn gs y ∘ q = y ∘ q := fun y =>
    funext fun a => Circ.listFn_apply_of_frame hfr y (q a) (fun h => h a rfl)
  have hcomp_q_rev : ∀ y, Circ.listFn gs.reverse y ∘ q = y ∘ q := fun y =>
    funext fun a => Circ.listFn_apply_of_frame hfr.reverse y (q a) (fun h => h a rfl)
  have hag_iff : ∀ z' z,
      AgreeOff q (Circ.listFn gs.reverse z') z ↔ AgreeOff q z' (Circ.listFn gs z) := by
    intro z' z
    constructor
    · intro h v hv
      have hv' : ∀ a, q a ≠ v := fun a ha => hv ⟨a, ha⟩
      have := Circ.listFn_congr_of_frame hfr (Circ.listFn gs.reverse z') z
        (fun w hw => h w fun ⟨a, ha⟩ => hw a ha) v hv'
      rwa [hrev_fwd] at this
    · intro h v hv
      have hv' : ∀ a, q a ≠ v := fun a ha => hv ⟨a, ha⟩
      have := Circ.listFn_congr_of_frame hfr.reverse z' (Circ.listFn gs z)
        (fun w hw => h w fun ⟨a, ha⟩ => hw a ha) v hv'
      rwa [Circ.listFn_reverse_apply] at this
  show Circ.listOp gs * Colour.blk q A = Colour.blk q A * Circ.listOp gs
  rw [Circ.listOp_classical _ hcl]
  ext z' z
  have hlhs : (mono (Circ.listFn gs) (fun _ => 1) * Colour.blk q A) z' z =
      Colour.blk q A (Circ.listFn gs.reverse z') z := by
    have := equiv_mono_mul_apply e (fun _ => 1) (Colour.blk q A) z' z
    simpa [e] using this
  rw [hlhs, mul_mono_apply, mul_one, Colour.blk_apply, Colour.blk_apply]
  by_cases h : AgreeOff q z' (Circ.listFn gs z)
  · rw [if_pos ((hag_iff z' z).2 h), if_pos h, hcomp_q_rev, hcomp_q, hA]
  · rw [if_neg (fun h' => h ((hag_iff z' z).1 h')), if_neg h]

/-- Lifting a `Colour.blk nw` operator that reads `sel = nw4 ∘ Sum.inl` to `Colour.blk nw4`
via `selOpG` and `liftOp Sum.inr`. -/
lemma blk_nw_to_nw4 {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {nw4 : NW4 h j CW CD → ι} (hnw4 : Function.Injective nw4)
    (M : Bits ι → Bits (Fin 4) → Op (NW h j CW CD)) :
    Colour.blk (fun x : NW h j CW CD => nw4 (.inr (.inr x)))
        (fun z => M z (z ∘ fun s : Fin 4 => nw4 (.inl s))) =
      Colour.blk nw4 (fun z => selOpG fun b : Bits (Fin 4) => liftOp Sum.inr (M z b)) := by
  let nw : NW h j CW CD → ι := fun x => nw4 (.inr (.inr x))
  let sel : Fin 4 → ι := fun s => nw4 (.inl s)
  ext z' z
  rw [Colour.blk_apply, Colour.blk_apply]
  simp only [selOpG, Matrix.of_apply, liftOp_apply (Sum.inr_injective (α := Unit))]
  have hiff : AgreeOff nw z' z ↔
      AgreeOff nw4 z' z ∧ (z' ∘ nw4) ∘ Sum.inl = (z ∘ nw4) ∘ Sum.inl ∧
        AgreeOff (Sum.inr : NW h j CW CD → Unit ⊕ NW h j CW CD)
          ((z' ∘ nw4) ∘ Sum.inr) ((z ∘ nw4) ∘ Sum.inr) := by
    constructor
    · intro hag
      refine ⟨fun v hv => hag v (fun ⟨x, hx⟩ => hv ⟨.inr (.inr x), hx⟩),
        funext fun s => hag (nw4 (.inl s)) (fun ⟨x, hx⟩ => by have := hnw4 hx; cases this),
        fun u hu => ?_⟩
      rcases u with ⟨⟩ | x
      · exact hag (nw4 (.inr (.inl ()))) (fun ⟨y, hy⟩ => by have := hnw4 hy; cases this)
      · exact absurd ⟨x, rfl⟩ hu
    · rintro ⟨hag4, hsel, hagR⟩ v hv
      by_cases hmem : ∃ w, nw4 w = v
      · obtain ⟨w, rfl⟩ := hmem
        rcases w with s | (⟨⟩ | x)
        · exact congrFun hsel s
        · exact hagR (.inl ()) (by rintro ⟨y, hy⟩; cases hy)
        · exact absurd ⟨x, rfl⟩ hv
      · exact hag4 v hmem
  by_cases hag : AgreeOff nw z' z
  · obtain ⟨h1, h2, h3⟩ := hiff.1 hag
    rw [if_pos hag, if_pos h1, if_pos h2, if_pos h3]
    have hsel_eq : (z' ∘ nw4) ∘ Sum.inl = z ∘ sel := h2
    rw [hsel_eq]
    rfl
  · rw [if_neg hag]
    split_ifs with h1 h2 h3
    · exact absurd (hiff.2 ⟨h1, h2, h3⟩) hag
    all_goals rfl

lemma listOp_hReg_sel_eq_blk_nw4 {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {nw4 : NW4 h j CW CD → ι} (hnw4 : Function.Injective nw4) :
    Circ.listOp (Circ.hReg (fun s : Fin 4 => nw4 (.inl s))) =
      Colour.blk nw4 (fun _ => HcG 4 (Unit ⊕ NW h j CW CD)) := by
  rw [← Colour.liftOp_eq_blk hnw4, HcG, ← Circ.listOp_map hnw4]
  congr 1

lemma selSignFlagOp_eq_blk_nw4 {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {nw4 : NW4 h j CW CD → ι} (hnw4 : Function.Injective nw4)
    {en : ι} (hen : ∀ x, en ≠ nw4 x) :
    selSignFlagOp en (fun s : Fin 4 => nw4 (.inl s)) (nw4 (.inr (.inl ()))) =
      Colour.blk nw4 (fun z => selOpG fun b : Bits (Fin 4) =>
        (if z en && Node.negB b then -1 else 1 : ℂ) •
          (if z en && Node.flagB b then (flagFlip : Op (Unit ⊕ NW h j CW CD)) else 1)) := by
  apply op_eq_of_mul_ketCol
  intro z
  have h1 := selSignFlagOp_eq_liftOp hnw4 (z en) (E := ketCol z) (fun y _ hy => by
    simp only [ketCol, Matrix.of_apply] at hy
    split_ifs at hy with heq
    · rw [heq]
    · exact absurd rfl hy)
  rw [h1, Colour.liftOp_eq_blk hnw4]
  ext z' u
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyz : y = z
  · subst hyz; rfl
  · simp [ketCol, hyz]

lemma preGradeOp_eq_blk_nw {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {nw : NW h j CW CD → ι} (hnw : Function.Injective nw)
    {adj en : ι} :
    preGradeOp adj en (nw Prog.gN) =
      Colour.blk nw (fun z =>
        if z en then (if z adj then (Prog.PhG : Op (NW h j CW CD))ᴴ else Prog.XG) else 1) := by
  apply op_eq_of_mul_ketCol
  intro z
  have h1 := preGradeOp_eq_liftOp hnw (z adj) (z en) (E := ketCol z) (fun y _ hy => by
    simp only [ketCol, Matrix.of_apply] at hy
    split_ifs at hy with heq
    · rw [heq]; exact ⟨rfl, rfl⟩
    · exact absurd rfl hy)
  rw [h1, Colour.liftOp_eq_blk hnw]
  ext z' u
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyz : y = z
  · subst hyz; rfl
  · simp [ketCol, hyz]

lemma postGradeOp_eq_blk_nw {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW]
    [Fintype CD] [DecidableEq CD] {nw : NW h j CW CD → ι} (hnw : Function.Injective nw)
    {adj en : ι} :
    postGradeOp adj en (nw Prog.gN) =
      Colour.blk nw (fun z =>
        if z en then (if z adj then (Prog.XG : Op (NW h j CW CD)) else Prog.PhG) else 1) := by
  apply op_eq_of_mul_ketCol
  intro z
  have h1 := postGradeOp_eq_liftOp hnw (z adj) (z en) (E := ketCol z) (fun y _ hy => by
    simp only [ketCol, Matrix.of_apply] at hy
    split_ifs at hy with heq
    · rw [heq]; exact ⟨rfl, rfl⟩
    · exact absurd rfl hy)
  rw [h1, Colour.liftOp_eq_blk hnw]
  ext z' u
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyz : y = z
  · subst hyz; rfl
  · simp [ketCol, hyz]

lemma walshTargetOp_eq_blk_nw (CSF : CoherentSeedFam) {l h : ℕ}
    {nw : NW (Round.hcL l h) (Round.jcL l h)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)
      (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h) → ι}
    (hnw : Function.Injective nw) (en : ι) (isPost : Bool)
    (seedFn : Bits ι → Bits (Fin ((CSF.fam l).r h))) :
    walshTargetOp CSF (fun d => nw (Prog.dN d)) en isPost seedFn =
      Colour.blk nw (fun z =>
        if z en then
          liftOp Prog.dN (if isPost then ((CSF.fam l).V h (seedFn z))ᴴ else (CSF.fam l).V h (seedFn z))
        else 1) := by
  have h1 : walshTargetOp CSF (fun d => nw (Prog.dN d)) en isPost seedFn =
      Colour.blk (nw ∘ Prog.dN) (fun z =>
        if z en then
          (if isPost then ((CSF.fam l).V h (seedFn z))ᴴ else (CSF.fam l).V h (seedFn z))
        else 1) := by
    ext z' z
    rw [walshTargetOp, Colour.blk_apply, Matrix.of_apply]
    rfl
  rw [h1, blk_comp_eq_liftOp hnw Prog.dN_injective]
  congr 1
  funext z
  cases z en
  · simp [liftOp_one Prog.dN_injective]
  · simp only [if_true]

lemma tprod_blk {Q : Type*} [Fintype Q] [DecidableEq Q] {q : Q → ι}
    (hq : Function.Injective q) :
    ∀ {n : ℕ} (A : Fin n → Bits ι → Op Q),
      (∀ i, Colour.ReadsOff q (A i)) →
      Node.tprod n (fun i => Colour.blk q (A i)) = Colour.blk q (fun z => Node.tprod n (fun i => A i z))
  | 0, _, _ => by
    simp only [Node.tprod_zero]
    exact (liftOp_one hq).symm.trans (Colour.liftOp_eq_blk hq 1)
  | n + 1, A, hA => by
    rw [Node.tprod_succ, tprod_blk hq (fun i => A i.succ) (fun i => hA i.succ)]
    have hR : Colour.ReadsOff q (fun z => Node.tprod n fun i => A i.succ z) := by
      intro z v
      refine congrArg (Node.tprod n) (funext fun i => hA i.succ z v)
    rw [blk_mul_blk hq hR]
    rfl

end NodeAlgebra

/-! ### Part 4: Four-scale node wire placement and `nodeAssemble` -/

section NodeAssemble

/-- Disjoint scratch domain of one four-scale node invocation:
* `gAdj`: `2 * 2^Lr * 2^Lin` retained adjoint-split indicators (computed once, uncomputed once),
* `selAnc : Fin 3`, `gradeAnc : Fin 2`,
* Walsh wrapper scratch (`wMode`, `wSeed`, `wTSeed`, `wEc`, `wWork`, `wAcc`),
* shared time-slot and colour ancillas (`tsE`, `tsAnc`, `colAnc`),
* shared slot-call scratch `Fin scrCall`. -/
abbrev NodeScrDom (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin scrCall : ℕ) : Type :=
  (Bits (Fin Lr) × Bits (Fin (Lin + 1))) ⊕
  (Fin 3 ⊕ Fin 2 ⊕
    ((Fin 2 ⊕ Fin ((CSF.fam l).r h) ⊕ Fin (CSF.tSeed hl h hh)) ⊕
     (Bits (Fin Lc) ⊕ (Bits (Fin Lc) × Fin ((CSF.fam l).r h)) ⊕ Unit)) ⊕
    (Unit ⊕ TsAnc (Round.hcL l h)
      (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h))) ⊕
     ColAncDom (Round.hcL l h) (Round.jcL l h)
       (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h) (ColAnc (Round.hcL l h)) ⊕
     Fin scrCall))

/-- Exact scratch width of one four-scale node invocation (depends only on `(Lr, Lc, Lin, scrCall)`). -/
noncomputable def nodeScrN (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin scrCall : ℕ) : ℕ :=
  Fintype.card (NodeScrDom CSF hl hh Lr Lc Lin scrCall)

lemma nodeScrN_eq (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin scrCall : ℕ) :
    nodeScrN CSF hl hh Lr Lc Lin scrCall =
      2 * (2 ^ Lr * 2 ^ Lin) +
      ((CSF.fam l).r h + 1) * 2 ^ Lc +
      (scrCall +
        2 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) +
        4 * Round.hcL l h + (CSF.fam l).r h + CSF.tSeed hl h hh + 55) := by
  unfold nodeScrN NodeScrDom
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_unit, card_TsAnc, ColWires.card_ColAncDom, card_ColAnc,
    pow_succ]
  ring

lemma nodeScrN_le (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin scrCall : ℕ) :
    nodeScrN CSF hl hh Lr Lc Lin scrCall ≤
      scrCall +
      2 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) +
      4 * Round.hcL l h + 2 * CSF.C_seed * (l + 1) ^ 4 + 55 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      ((CSF.fam l).r h + 2) * 2 ^ Lc := by
  rw [nodeScrN_eq]
  have hr := CSF.r_le hl h hh
  have ht := CSF.tSeed_le hl h hh
  have hpow : (l + 1) ^ 3 ≤ (l + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hr4 : (CSF.fam l).r h ≤ CSF.C_seed * (l + 1) ^ 4 :=
    hr.trans (Nat.mul_le_mul_left _ hpow)
  have hrc : ((CSF.fam l).r h + 1) * 2 ^ Lc ≤ ((CSF.fam l).r h + 2) * 2 ^ Lc :=
    Nat.mul_le_mul_right _ (by omega)
  have h2c : 2 * CSF.C_seed * (l + 1) ^ 4 =
      CSF.C_seed * (l + 1) ^ 4 + CSF.C_seed * (l + 1) ^ 4 := by ring
  omega

/-- Full wire domain of one four-scale node invocation. -/
abbrev NodeDom (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin Kper wP scrCall : ℕ) : Type :=
  ((Fin Lr ⊕ Fin Lc ⊕ Fin Lin) ⊕ (Bits (Fin Lr) × Bits (Fin Lin)) ⊕ (Unit ⊕ Unit)) ⊕
  (PW l (h + 1) ⊕
   (Fin (2 ^ Round.hcL l h) × Fin 3 × Fin Kper × Fin (wP + wP)) ⊕
   NodeScrDom CSF hl hh Lr Lc Lin scrCall)

/-- Injective placement of a four-scale node's wires into an arbitrary ambient wire type `ι`. -/
structure NodeWires (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) (Lr Lc Lin Kper wP scrCall : ℕ) (ι : Type) where
  e : NodeDom CSF hl hh Lr Lc Lin Kper wP scrCall → ι
  inj : Function.Injective e

namespace NodeWires

variable {CSF : CoherentSeedFam} {l : ℕ} {hl : 4095 ≤ l} {h : ℕ} {hh : h < Depth.kk l + 1}
variable {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
variable (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)

lemma ne_of {a b : NodeDom CSF hl hh Lr Lc Lin Kper wP scrCall} (hab : a ≠ b) : W.e a ≠ W.e b :=
  fun h' => hab (W.inj h')

/-- Row label wires (read-only). -/
def labR (i : Fin Lr) : ι := W.e (.inl (.inl (.inl i)))
/-- Column label wires (read-only). -/
def labC (j : Fin Lc) : ι := W.e (.inl (.inl (.inr (.inl j))))
/-- Internal label wires (read-only). -/
def labIn (k : Fin Lin) : ι := W.e (.inl (.inl (.inr (.inr k))))
/-- Combined split label `(labR, labC, labIn)` (read-only). -/
def lab : Fin (Lr + Lc + Lin) → ι := Fin.append (Fin.append W.labR W.labC) W.labIn
/-- Retained combined one-hot indicators `gIn` (read-only). -/
def gIn (p : Bits (Fin Lr) × Bits (Fin Lin)) : ι := W.e (.inl (.inr (.inl p)))
/-- Direction / adjoint flag wire (read-only). -/
def adj : ι := W.e (.inl (.inr (.inr (.inl ()))))
/-- Enable wire (read-only). -/
def en : ι := W.e (.inl (.inr (.inr (.inr ()))))
/-- Extended split label `(labR, labC, Fin.snoc labIn adj)`. -/
def labAdj : Fin (Lr + Lc + Lin + 1) → ι := Fin.snoc W.lab W.adj
/-- Target persistent wires `PW l (h + 1) = WW4 (h + 1) ⊕ DW (h + 1)`. -/
def targ (v : PW l (h + 1)) : ι := W.e (.inr (.inl v))
/-- Four-scale node wires `NW4` placed via `Round.eN4 h`. -/
noncomputable def nw4 (v : NW4 (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)
    (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)) : ι :=
  W.targ (Round.eN4 h v)
/-- Four selector wires inside `targ`. -/
noncomputable def sel (s : Fin 4) : ι := W.nw4 (.inl s)
/-- Outer four-scale flag wire inside `targ`. -/
noncomputable def flag4 : ι := W.nw4 (.inr (.inl ()))
/-- Inner node wires `NW` inside `targ`. -/
noncomputable def nw (v : NW (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)
    (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)) : ι :=
  W.nw4 (.inr (.inr v))
/-- Timestamp wires inside `nw`. -/
noncomputable def ts (k : Fin (Round.hcL l h + 1)) : ι := W.nw (.inl k)
/-- Piece signal wires `WN` inside `nw`. -/
noncomputable def sig (w : Prog.WN (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ι :=
  W.nw (.inr (.inl w))
/-- Graded data wires `DQ` inside `nw`. -/
noncomputable def dat (d : Prog.DQ (Round.hcL l h) (Round.jcL l h)
    (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)) : ι :=
  W.nw (.inr (.inr d))
/-- Signal ⊕ graded data wires inside `nw`. -/
noncomputable def nod : Prog.WN (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h) ⊕
    Prog.DQ (Round.hcL l h) (Round.jcL l h)
      (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h) → ι :=
  Sum.elim W.sig W.dat
/-- Grade wire `gN` inside `nw`. -/
noncomputable def grade : ι := W.nw Prog.gN
/-- Node data wires `DW (h + 1)` inside `nw`. -/
noncomputable def dw (d : DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1)) : ι := W.nw (Prog.dN d)
/-- Pending phase-state registers indexed by `(τ, d, u, β)`. -/
def res (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3) (u : Fin Kper) (β : Fin (wP + wP)) : ι :=
  W.e (.inr (.inr (.inl (τ, d, u, β))))
/-- Flattened pending phase-state registers for `revSwapPend` (`Fin S → Fin (3 * Kper) → ...`). -/
def resFlat (τ : Fin (2 ^ Round.hcL l h)) (k : Fin (3 * Kper)) (β : Fin (wP + wP)) : ι :=
  W.res τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 β
/-- All node scratch wires. -/
def scr (s : NodeScrDom CSF hl hh Lr Lc Lin scrCall) : ι := W.e (.inr (.inr (.inr s)))
/-- Once-per-invocation split indicators `gAdj`. -/
def gAdj (q : Bits (Fin Lr) × Bits (Fin (Lin + 1))) : ι := W.scr (.inl q)
/-- Ancillas for `selSignFlagG` (`Fin 3`). -/
def selAnc (i : Fin 3) : ι := W.scr (.inr (.inl i))
/-- Ancillas for `preGradeG` / `postGradeG` (`Fin 2`). -/
def gradeAnc (i : Fin 2) : ι := W.scr (.inr (.inr (.inl i)))
/-- Mode bits for `walshWordWrap` (`Fin 2`). -/
def wMode (i : Fin 2) : ι := W.scr (.inr (.inr (.inr (.inl (.inl (.inl i))))))
/-- Seed register for `walshWordWrap`. -/
def wSeed (i : Fin ((CSF.fam l).r h)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inl (.inr (.inl i)))))))
/-- Internal temporary scratch for `CSF.gates`. -/
def wTSeed (t : Fin (CSF.tSeed hl h hh)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inl (.inr (.inr t)))))))
/-- Column one-hot indicators for Walsh `extRead`. -/
def wEc (c : Bits (Fin Lc)) : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inl c))))))
/-- Workspace for Walsh `extRead`. -/
def wWork (q : Bits (Fin Lc) × Fin ((CSF.fam l).r h)) : ι :=
  W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inl q)))))))
/-- Accumulator wire for Walsh `extRead`. -/
def wAcc : ι := W.scr (.inr (.inr (.inr (.inl (.inr (.inr (.inr ())))))))
/-- Time-slot enable ancilla `eAnc`. -/
def tsE : ι := W.scr (.inr (.inr (.inr (.inr (.inl ())))))
/-- Shared `TsAnc` slice across all `2 ^ hcL l h` time slots. -/
def tsAnc (a : TsAnc (Round.hcL l h)
    (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
      (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)))) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
/-- Shared `ColAncDom` slice across all `2 ^ hcL l h` time slots. -/
def colAnc (a : ColAncDom (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h) (ColAnc (Round.hcL l h))) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
/-- Shared `Fin scrCall` scratch across all `3 * 2 ^ hcL l h` slot calls. -/
def callScr (s : Fin scrCall) : ι :=
  W.scr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))

/-- Wire map passed into `walshWordWrap`. -/
noncomputable def walshPhi :
    ((Fin 2 ⊕ (Fin ((CSF.fam l).r h) ⊕ DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) (h + 1))) ⊕
      Fin (CSF.tSeed hl h hh)) → ι
  | .inl (.inl k) => W.wMode k
  | .inl (.inr (.inl i)) => W.wSeed i
  | .inl (.inr (.inr d)) => W.dw d
  | .inr t => W.wTSeed t

/-- All wires of this node placement. -/
def Touch (v : ι) : Prop := ∃ x, W.e x = v

/-- Clean pending-state and node scratch wires. -/
def Clean (z : Bits ι) : Prop :=
  (∀ τ d u β, z (W.res τ d u β) = false) ∧ (∀ s, z (W.scr s) = false)

/-- Full input support invariant of `nodeAssemble`. -/
def Good (z : Bits ι) : Prop := GoodG W.labR W.labIn W.gIn z ∧ W.Clean z

lemma targ_injective : Function.Injective W.targ := fun _ _ h' => by
  have := W.inj h'; simpa using this

lemma nw4_injective : Function.Injective W.nw4 :=
  W.targ_injective.comp (Round.eN4 h).injective

lemma nw_injective : Function.Injective W.nw :=
  W.nw4_injective.comp (Sum.inr_injective.comp Sum.inr_injective)

lemma res_injective :
    ∀ τ₁ d₁ u₁ β₁ τ₂ d₂ u₂ β₂,
      W.res τ₁ d₁ u₁ β₁ = W.res τ₂ d₂ u₂ β₂ → τ₁ = τ₂ ∧ d₁ = d₂ ∧ u₁ = u₂ ∧ β₁ = β₂ := by
  intro τ₁ d₁ u₁ β₁ τ₂ d₂ u₂ β₂ h'
  have := W.inj h'; simpa using this

lemma resFlat_injective :
    ∀ τ₁ k₁ β₁ τ₂ k₂ β₂,
      W.resFlat τ₁ k₁ β₁ = W.resFlat τ₂ k₂ β₂ → τ₁ = τ₂ ∧ k₁ = k₂ ∧ β₁ = β₂ := by
  intro τ₁ k₁ β₁ τ₂ k₂ β₂ h'
  have h1 := W.res_injective _ _ _ _ _ _ _ _ h'
  refine ⟨h1.1, ?_, h1.2.2.2⟩
  exact finProdFinEquiv.symm.injective (Prod.ext h1.2.1 h1.2.2.1)

lemma lab_mem_inl (a : Fin (Lr + Lc + Lin)) :
    ∃ x : Fin Lr ⊕ Fin Lc ⊕ Fin Lin, W.lab a = W.e (.inl (.inl x)) := by
  refine Fin.addCases (fun i1 => ?_) (fun k => ?_) a
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i1
    · exact ⟨.inl i, by simp [NodeWires.lab, NodeWires.labR]⟩
    · exact ⟨.inr (.inl j), by simp [NodeWires.lab, NodeWires.labC]⟩
  · exact ⟨.inr (.inr k), by simp [NodeWires.lab, NodeWires.labIn]⟩

lemma labAdj_mem_inl (a : Fin (Lr + Lc + Lin + 1)) :
    ∃ x, W.labAdj a = W.e (.inl x) := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · exact ⟨.inr (.inr (.inl ())), by simp [NodeWires.labAdj, NodeWires.adj]⟩
  · obtain ⟨x, hx⟩ := W.lab_mem_inl b
    exact ⟨.inl x, by simp [NodeWires.labAdj, hx]⟩

lemma labAdj_ne_en (a : Fin (Lr + Lc + Lin + 1)) : W.labAdj a ≠ W.en := by
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp only [NodeWires.labAdj, Fin.snoc_last]; exact W.ne_of (by simp)
  · simp only [NodeWires.labAdj, Fin.snoc_castSucc]
    obtain ⟨x, hx⟩ := W.lab_mem_inl b
    rw [hx]; exact W.ne_of (by simp)

lemma labAdj_eq_append :
    W.labAdj = Fin.append (Fin.append W.labR W.labC) (Fin.snoc W.labIn W.adj) := by
  funext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp only [NodeWires.labAdj, Fin.snoc_last]
    have h1 : Fin.last (Lr + Lc + Lin) = Fin.natAdd (Lr + Lc) (Fin.last Lin) := by
      ext; simp [Fin.last]
    rw [h1, Fin.append_right, Fin.snoc_last]
  · simp only [NodeWires.labAdj, Fin.snoc_castSucc]
    refine Fin.addCases (fun i1 => ?_) (fun k => ?_) b
    · have h1 : (Fin.castAdd Lin i1).castSucc = Fin.castAdd (Lin + 1) i1 := by ext; rfl
      rw [h1, Fin.append_left, NodeWires.lab, Fin.append_left]
    · have h1 : (Fin.natAdd (Lr + Lc) k).castSucc = Fin.natAdd (Lr + Lc) k.castSucc := by
        ext; simp
      rw [h1, Fin.append_right, Fin.snoc_castSucc, NodeWires.lab, Fin.append_right]

lemma lab_ne_resFlat (a : Fin (Lr + Lc + Lin)) (τ : Fin (2 ^ Round.hcL l h))
    (k : Fin (3 * Kper)) (β : Fin (wP + wP)) : W.lab a ≠ W.resFlat τ k β := by
  obtain ⟨x, hx⟩ := W.lab_mem_inl a
  rw [hx]; exact W.ne_of (by simp)

lemma labAdj_ne_res (a : Fin (Lr + Lc + Lin + 1)) (τ : Fin (2 ^ Round.hcL l h))
    (d : Fin 3) (u : Fin Kper) (β : Fin (wP + wP)) : W.labAdj a ≠ W.res τ d u β := by
  obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
  rw [hx]; exact W.ne_of (by simp)

lemma labAdj_ne_nw4 (a : Fin (Lr + Lc + Lin + 1)) (x : NW4 _ _ _ _) : W.labAdj a ≠ W.nw4 x := by
  obtain ⟨u, hu⟩ := W.labAdj_mem_inl a
  rw [hu]; exact W.ne_of (by simp)

lemma nw_eq_sumElim : W.nw = Sum.elim W.ts (Sum.elim W.sig W.dat) := by
  funext x; rcases x with k | (w | d) <;> rfl

noncomputable def colWires : ColWires ι (Round.hcL l h) (Round.jcL l h)
    (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)
    (DW (Depth.bexp l) (Round.hcL l) (Round.jcL l) h)
    (ColAnc (Round.hcL l h)) where
  e := Sum.elim
    (Sum.elim
      (Sum.elim W.sel (fun i : Fin 2 => if i = 0 then W.adj else W.en))
      W.nod)
    W.colAnc
  inj := by
    rintro (((s₁ | i₁) | n₁) | a₁) (((s₂ | i₂) | n₂) | a₂) hab <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hab
    · exact congrArg (fun s => Sum.inl (Sum.inl (Sum.inl s))) (Sum.inl_injective (W.nw4_injective hab))
    · exfalso; fin_cases i₂ <;> exact W.ne_of (by simp) hab
    · exfalso
      have h' : W.nw4 (.inl s₁) = W.nw4 (.inr (.inr (.inr n₂))) := by
        rcases n₂ with w | d <;> exact hab
      exact absurd (W.nw4_injective h') (by simp)
    · exfalso; exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₁ <;> exact W.ne_of (by simp) hab
    · fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact absurd hab (W.ne_of (by simp))
      · exact absurd hab (W.ne_of (by simp))
      · rfl
    · exfalso
      fin_cases i₁ <;> rcases n₂ with w | d <;> exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₁ <;> exact W.ne_of (by simp) hab
    · exfalso
      have h' : W.nw4 (.inr (.inr (.inr n₁))) = W.nw4 (.inl s₂) := by
        rcases n₁ with w | d <;> exact hab
      exact absurd (W.nw4_injective h') (by simp)
    · exfalso
      fin_cases i₂ <;> rcases n₁ with w | d <;> exact W.ne_of (by simp) hab
    · have h' : W.nw (.inr n₁) = W.nw (.inr n₂) := by
        rcases n₁ with w₁ | d₁ <;> rcases n₂ with w₂ | d₂ <;> exact hab
      exact congrArg (fun n => Sum.inl (Sum.inr n)) (Sum.inr_injective (W.nw_injective h'))
    · exfalso; rcases n₁ with w | d <;> exact W.ne_of (by simp) hab
    · exfalso; exact W.ne_of (by simp) hab
    · exfalso; fin_cases i₂ <;> exact W.ne_of (by simp) hab
    · exfalso; rcases n₂ with w | d <;> exact W.ne_of (by simp) hab
    · have := W.inj hab; simp_all

lemma colWires_sel : W.colWires.sel = W.sel := rfl
lemma colWires_adj : W.colWires.adj = W.adj := rfl
lemma colWires_en : W.colWires.en = W.en := rfl
lemma colWires_nod : W.colWires.nod = W.nod := rfl
lemma colWires_anc : W.colWires.anc = W.colAnc := rfl

lemma gSplitDisj : GSplitDisj W.gIn W.adj W.gAdj where
  hgAdj := fun _ _ h' => by have := W.inj h'; simpa using this
  hgIn_adj := fun _ => W.ne_of (by simp)
  hgIn_gAdj := fun _ _ => W.ne_of (by simp)
  hadj_gAdj := fun _ => W.ne_of (by simp)

lemma gradeWires : GradeWires W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_g := W.ne_of (by simp)
  adj_ne_a1 := W.ne_of (by simp)
  adj_ne_a2 := W.ne_of (by simp)
  en_ne_g := W.ne_of (by simp)
  en_ne_a1 := W.ne_of (by simp)
  en_ne_a2 := W.ne_of (by simp)
  g_ne_a1 := W.ne_of (by simp)
  g_ne_a2 := W.ne_of (by simp)
  a1_ne_a2 := W.ne_of (by simp)

lemma selSignWires : SelSignWires W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) where
  sel_inj := fun _ _ h' => Sum.inl_injective (W.nw4_injective h')
  en_ne_sel := fun _ => W.ne_of (by simp)
  en_ne_f := W.ne_of (by simp)
  en_ne_a0 := W.ne_of (by simp)
  en_ne_a1 := W.ne_of (by simp)
  en_ne_a2 := W.ne_of (by simp)
  f_ne_sel := fun s h' => by have := W.nw4_injective h'; cases this
  f_ne_a0 := W.ne_of (by simp)
  f_ne_a1 := W.ne_of (by simp)
  f_ne_a2 := W.ne_of (by simp)
  a0_ne_sel := fun _ => W.ne_of (by simp)
  a1_ne_sel := fun _ => W.ne_of (by simp)
  a2_ne_sel := fun _ => W.ne_of (by simp)
  a0_ne_a1 := W.ne_of (by simp)
  a0_ne_a2 := W.ne_of (by simp)
  a1_ne_a2 := W.ne_of (by simp)

lemma walshPhi_injective : Function.Injective W.walshPhi := by
  rintro ((k₁ | (i₁ | d₁)) | t₁) ((k₂ | (i₂ | d₂)) | t₂) hab <;>
    simp only [walshPhi] at hab
  · have := W.inj hab; simp_all
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have := W.inj hab; simp_all
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact congrArg (fun d => Sum.inl (Sum.inr (Sum.inr d))) (Prog.dN_injective (W.nw_injective hab))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · exact absurd hab (W.ne_of (by simp))
  · have := W.inj hab; simp_all

lemma en_ne_walshPhi : ∀ x, W.en ≠ W.walshPhi x := by
  rintro ((k | (i | d)) | t) <;> exact W.ne_of (by simp)

lemma extReadWires : ExtReadWires W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed where
  hec := fun _ _ h' => by have := W.inj h'; simpa using this
  hW := fun _ _ h' => by have := W.inj h'; simpa using this
  hdst := fun _ _ h' => by have := W.inj h'; simpa using this
  hlc_ec := fun _ _ => W.ne_of (by simp)
  hg_ec := fun _ _ => W.ne_of (by simp)
  hg_W := fun _ _ => W.ne_of (by simp)
  hg_acc := fun _ => W.ne_of (by simp)
  hg_dst := fun _ _ => W.ne_of (by simp)
  hlc_dst := fun _ _ => W.ne_of (by simp)
  hec_W := fun _ _ => W.ne_of (by simp)
  hec_acc := fun _ => W.ne_of (by simp)
  hec_dst := fun _ _ => W.ne_of (by simp)
  hW_acc := fun _ => W.ne_of (by simp)
  hW_dst := fun _ _ => W.ne_of (by simp)
  hacc_dst := fun _ => W.ne_of (by simp)

lemma timeSlotDisj : TimeSlotDisj W.adj W.en W.tsE W.ts W.sig W.dat W.tsAnc where
  adj_ne_en := W.ne_of (by simp)
  adj_ne_eAnc := W.ne_of (by simp)
  en_ne_eAnc := W.ne_of (by simp)
  inj_φ := by rw [← W.nw_eq_sumElim]; exact W.nw_injective
  inj_anc := fun _ _ h' => by have := W.inj h'; simpa using this
  adj_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  en_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  eAnc_ne_φ := fun x => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)
  adj_ne_anc := fun _ => W.ne_of (by simp)
  en_ne_anc := fun _ => W.ne_of (by simp)
  eAnc_ne_anc := fun _ => W.ne_of (by simp)
  φ_ne_anc := fun x _ => by rw [← W.nw_eq_sumElim]; exact W.ne_of (by simp)

end NodeWires

section AssemblyDefs

variable {CSF : CoherentSeedFam} {l : ℕ} {hl : 4095 ≤ l} {h : ℕ} {hh : h < Depth.kk l + 1}
variable {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Child unitary table decoded from `P` at ambient state `z`. -/
noncomputable def nodeChildU (hl : 4095 ≤ l)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι) (z : Bits ι)
    (p r : Bits (Prog.FW (Round.hcL l h) (Round.jcL l h))) : Op (PW l h) :=
  Round.decU hl h
    ((P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).2 (Round.encBL hl h p, Round.encBL hl h r))

/-- Pending phase-state operator consumed by slot `(τ, d)` after `revSwapPend`. -/
noncomputable def slotPend (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3) : Op ι :=
  ((List.finRange Kper).map fun u =>
    pendOne W.labAdj (W.res τ d u)
      (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ) d u)).prod

/-- Admissibility invariant provided to slot call `(τ, d)`: valid `gAdj` indicators, clean
shared `callScr`, and clean own pending-state registers `W.res τ d`. -/
def SlotAdm (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3) (z : Bits ι) : Prop :=
  GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z ∧
  (∀ s : Fin scrCall, z (W.callScr s) = false) ∧
  (∀ u β, z (W.res τ d u β) = false)

/-- Pre-step seed table (`if adj then s_V else s_W`) indexed by `(r, c, Fin.snoc a adj)`. -/
def preSeedTable
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (a' : Bits (Fin (Lin + 1))) :
    Bits (Fin ((CSF.fam l).r h)) :=
  if a' (Fin.last Lin) then (P r c (Fin.init a')).1.1 else (P r c (Fin.init a')).1.2

/-- Post-step seed table (`if adj then s_W else s_V`) indexed by `(r, c, Fin.snoc a adj)`. -/
def postSeedTable
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (r : Bits (Fin Lr)) (c : Bits (Fin Lc)) (a' : Bits (Fin (Lin + 1))) :
    Bits (Fin ((CSF.fam l).r h)) :=
  if a' (Fin.last Lin) then (P r c (Fin.init a')).1.2 else (P r c (Fin.init a')).1.1

/-- Pre-step Walsh `extRead` seed loader reusing `gAdj`. -/
def preWalshLoad (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) :
    List (Gate ι) :=
  extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (preSeedTable P)

/-- Post-step Walsh `extRead` seed loader reusing `gAdj`. -/
def postWalshLoad (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) :
    List (Gate ι) :=
  extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (postSeedTable P)

/-- Pre-step coherent Walsh basis-word gate list (`isPost = false`). -/
noncomputable def preWalshGates (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) :
    List (Gate ι) :=
  walshWordWrap CSF hl hh W.walshPhi W.en false (preWalshLoad W P)

/-- Post-step coherent Walsh basis-word gate list (`isPost = true`). -/
noncomputable def postWalshGates (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) :
    List (Gate ι) :=
  walshWordWrap CSF hl hh W.walshPhi W.en true (postWalshLoad W P)

/-- **Four-scale node assembly `nodeAssemble`**:
1. `gSplitAdj` (once),
2. `revSwapPend` on the `2 ^ hcL l h` slot pending-state array,
3. selector `H` + `selSignFlagG`,
4. pre-Walsh (`isPost = false`, `extRead` on `gAdj`) + `preGradeG`,
5. `circSeqFin` over `τ : Fin (2 ^ hcL l h)` of `timeSlotG` wrapping `colourStepG`
   (sharing `TsAnc`, `ColAncDom`, and `Fin scrCall` across all slots),
6. `postGradeG` + post-Walsh (`isPost = true`, `extRead` on `gAdj`),
7. selector `H`,
8. `gSplitAdj.reverse` (once). -/
noncomputable def nodeAssemble (CSF : CoherentSeedFam) {l : ℕ} (hl : 4095 ≤ l)
    {h : ℕ} (hh : h < Depth.kk l + 1) {Lr Lc Lin Kper wP scrCall : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι]
    (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι) : Circ ι :=
  let preList : List (Gate ι) :=
    gSplitAdj W.gIn W.adj W.gAdj ++
    revSwapPend W.adj W.resFlat ++
    Circ.hReg W.sel ++
    selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
    preWalshGates CSF hl hh W P ++
    preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  let loopCirc : Circ ι :=
    circSeqFin fun τ : Fin (2 ^ Round.hcL l h) =>
      timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ))
  let postList : List (Gate ι) :=
    postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
    postWalshGates CSF hl hh W P ++
    Circ.hReg W.sel ++
    (gSplitAdj W.gIn W.adj W.gAdj).reverse
  ((Circ.ofList preList).seq loopCirc).seq (Circ.ofList postList)

/-! ### Elementary status of `nodeAssemble` -/

lemma hReg_elem {m : ℕ} (r : Fin m → ι) : ∀ g ∈ Circ.hReg r, g.Elem := by
  intro g hg
  simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
  obtain ⟨_, _, rfl⟩ := hg
  trivial

/-- **`nodeAssemble` is directly `Circ.Elem`** whenever every slot call `cCall τ d` is `Elem`. -/
theorem nodeAssemble_elem (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι}
    (hCall : ∀ τ d, (cCall τ d).Elem) :
    (nodeAssemble CSF hl hh W P cCall).Elem := by
  have hPreW : ∀ g ∈ preWalshGates CSF hl hh W P, g.Elem :=
    walshWordWrap_elem CSF hl hh W.walshPhi_injective W.en_ne_walshPhi false
      (extRead_elem W.extReadWires _)
  have hPostW : ∀ g ∈ postWalshGates CSF hl hh W P, g.Elem :=
    walshWordWrap_elem CSF hl hh W.walshPhi_injective W.en_ne_walshPhi true
      (extRead_elem W.extReadWires _)
  have hPre : ∀ g ∈
      gSplitAdj W.gIn W.adj W.gAdj ++
      revSwapPend W.adj W.resFlat ++
      Circ.hReg W.sel ++
      selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
      preWalshGates CSF hl hh W P ++
      preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1), g.Elem :=
    elem_append
      (elem_append
        (elem_append
          (elem_append
            (elem_append
              (gSplitAdj_elem W.gSplitDisj)
              (revSwapPend_elem W.resFlat_injective (fun _ _ _ => W.ne_of (by simp))))
            (hReg_elem W.sel))
          (selSignFlagG_elem W.selSignWires))
        hPreW)
      (preGradeG_elem W.gradeWires)
  have hPost : ∀ g ∈
      postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
      postWalshGates CSF hl hh W P ++
      Circ.hReg W.sel ++
      (gSplitAdj W.gIn W.adj W.gAdj).reverse, g.Elem :=
    elem_append
      (elem_append
        (elem_append (postGradeG_elem W.gradeWires) hPostW)
        (hReg_elem W.sel))
      (elem_reverse (gSplitAdj_elem W.gSplitDisj))
  unfold nodeAssemble
  refine Circ.Elem.seq (Circ.Elem.seq (Circ.elem_ofList hPre) ?_) (Circ.elem_ofList hPost)
  refine circSeqFin_elem _ fun τ => ?_
  exact timeSlotG_elem W.timeSlotDisj
    (elem_colourStepG (prepLG_spec W.colWires _) (colQG_spec W.colWires _)
      (chMdG_spec W.colWires) (hCall τ))

/-! ### Record theorem `records_nodeAssemble` -/

private lemma pendAll_split_slots (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2)) :
    pendAll W.labAdj W.resFlat
      (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    ((List.finRange (2 ^ Round.hcL l h)).map fun τ =>
      slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * slotPend W slotQ τ 2)).prod := by
  let S := 2 ^ Round.hcL l h
  let f : Fin S × Fin (3 * Kper) → Op ι := fun p =>
    pendOne W.labAdj (W.resFlat p.1 p.2)
      (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
        (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2)
  have hslot : ∀ τ : Fin S,
      slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * slotPend W slotQ τ 2) =
        ((List.finRange 3 ×ˢ List.finRange Kper).map fun du => f (τ, finProdFinEquiv du)).prod := by
    intro τ
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    have hprod3 : List.finRange 3 ×ˢ List.finRange Kper =
        (List.finRange Kper).map (Prod.mk (0 : Fin 3)) ++
        ((List.finRange Kper).map (Prod.mk (1 : Fin 3)) ++
         (List.finRange Kper).map (Prod.mk (2 : Fin 3))) := by
      rw [hfin3]
      simp [SProd.sprod, List.product]
    have hrf : ∀ (d : Fin 3) (u : Fin Kper),
        W.resFlat τ (finProdFinEquiv (d, u)) = W.res τ d u := fun d u =>
      funext fun β => by simp [NodeWires.resFlat]
    rw [hprod3, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [slotPend, List.map_map, Function.comp_def, f, hrf, Equiv.symm_apply_apply]
  simp_rw [hslot]
  have hflat : ∀ (L : List (Fin S)),
      (L.map fun τ => ((List.finRange 3 ×ˢ List.finRange Kper).map
          fun du => f (τ, finProdFinEquiv du)).prod).prod =
        ((L.flatMap fun τ => (List.finRange 3 ×ˢ List.finRange Kper).map
          fun du => (τ, finProdFinEquiv du)).map f).prod := by
    intro L
    induction L with
    | nil => simp
    | cons τ L ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_map, Function.comp_def, ih]
  rw [hflat]
  have hperm : ((List.finRange S).flatMap fun τ =>
      (List.finRange 3 ×ˢ List.finRange Kper).map fun du => (τ, finProdFinEquiv du)).Perm
      (List.finRange S ×ˢ List.finRange (3 * Kper)) := by
    have hnd1 : ((List.finRange S).flatMap fun τ =>
        (List.finRange 3 ×ˢ List.finRange Kper).map fun du => (τ, finProdFinEquiv du)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun τ _ => ((List.nodup_finRange 3).product (List.nodup_finRange Kper)).map
        (fun a b hab => finProdFinEquiv.injective (Prod.mk.inj hab).2), ?_⟩
      refine (List.nodup_finRange S).pairwise_of_forall_ne fun τ₁ _ τ₂ _ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨_, -, rfl⟩ := hx1
      obtain ⟨_, -, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
    have hnd2 := (List.nodup_finRange S).product (List.nodup_finRange (3 * Kper))
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro p
    rcases p with ⟨τ, k⟩
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · intro _; exact List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩
    · intro _
      exact ⟨τ, List.mem_finRange _, finProdFinEquiv.symm k,
        List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩,
        Prod.ext rfl (Equiv.apply_symm_apply finProdFinEquiv k)⟩
  have hlab_f : ∀ a τ k β, W.labAdj a ≠ W.resFlat τ k β := fun a τ k β =>
    W.labAdj_ne_res a τ _ _ β
  exact (pendAll_eq_perm W.resFlat_injective hlab_f _ hperm).symm

private lemma slotPend_isPending (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3) :
    IsPendingOp W.colWires (fun v => ∃ u β, W.res τ d u β = v) (slotPend W slotQ τ d) := by
  classical
  have hdisj : ∀ v, (∃ u β, W.res τ d u β = v) → ¬W.colWires.Mut v := by
    rintro v ⟨u, β, rfl⟩ (⟨x, hx⟩ | ⟨a, ha⟩)
    · rcases x with w | c <;> exact W.ne_of (by simp) hx
    · exact W.ne_of (by simp) ha
  have hlab_nm : ∀ a, ¬W.colWires.Mut (W.labAdj a) := by
    intro a hm
    obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
    rcases hm with ⟨y, hy⟩ | ⟨y, hy⟩
    · rcases y with w | c <;> exact W.ne_of (by simp) (hy.trans hx)
    · exact W.ne_of (by simp) (hy.trans hx)
  unfold slotPend
  generalize List.finRange Kper = L
  induction L with
  | nil => exact IsPendingOp.one W.colWires _
  | cons u L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (IsPendingOp.pend hdisj hlab_nm (fun β => ⟨u, β, rfl⟩) _).mul hdisj ih

private structure NodeBaseInv (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (z : Bits ι) : Prop where
  gAdj     : GoodG W.labR (Fin.snoc W.labIn W.adj) W.gAdj z
  res      : ∀ τ d u β, z (W.res τ d u β) = false
  selAnc   : ∀ s : Fin 3, z (W.selAnc s) = false
  gradeAnc : ∀ s : Fin 2, z (W.gradeAnc s) = false
  wMode    : ∀ k : Fin 2, z (W.wMode k) = false
  wSeed    : ∀ i, z (W.wSeed i) = false
  wTSeed   : ∀ t, z (W.wTSeed t) = false
  wEc      : ∀ c, z (W.wEc c) = false
  wWork    : ∀ q, z (W.wWork q) = false
  wAcc     : z W.wAcc = false
  tsE      : z W.tsE = false
  tsAnc    : ∀ a, z (W.tsAnc a) = false
  colClean : W.colWires.CleanLocal z
  callScr  : ∀ s : Fin scrCall, z (W.callScr s) = false

private lemma nodeBaseInv_of_agreeOff_nw4 (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    {z z' : Bits ι} (hag : AgreeOff W.nw4 z z') (h' : NodeBaseInv W z') : NodeBaseInv W z := by
  have hEq : ∀ v, (∀ x, W.nw4 x ≠ v) → z v = z' v := fun v hv => hag v (fun ⟨x, hx⟩ => hv x hx)
  have hEq_inl : ∀ x, z (W.e (.inl x)) = z' (W.e (.inl x)) := fun x =>
    hEq _ (fun _ => W.ne_of (by simp))
  have hEq_res : ∀ τ d u β, z (W.res τ d u β) = z' (W.res τ d u β) := fun _ _ _ _ =>
    hEq _ (fun _ => W.ne_of (by simp))
  have hEq_scr : ∀ s, z (W.scr s) = z' (W.scr s) := fun _ =>
    hEq _ (fun _ => W.ne_of (by simp))
  refine
    { gAdj := fun r a' => ?_
      res := fun τ d u β => (hEq_res τ d u β).trans (h'.res τ d u β)
      selAnc := fun s => (hEq_scr _).trans (h'.selAnc s)
      gradeAnc := fun s => (hEq_scr _).trans (h'.gradeAnc s)
      wMode := fun k => (hEq_scr _).trans (h'.wMode k)
      wSeed := fun i => (hEq_scr _).trans (h'.wSeed i)
      wTSeed := fun t => (hEq_scr _).trans (h'.wTSeed t)
      wEc := fun c => (hEq_scr _).trans (h'.wEc c)
      wWork := fun q => (hEq_scr _).trans (h'.wWork q)
      wAcc := (hEq_scr _).trans h'.wAcc
      tsE := (hEq_scr _).trans h'.tsE
      tsAnc := fun a => (hEq_scr _).trans (h'.tsAnc a)
      colClean := fun a => (hEq_scr _).trans (h'.colClean a)
      callScr := fun s => (hEq_scr _).trans (h'.callScr s) }
  have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hEq_inl _
  have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj := funext fun k =>
    Fin.lastCases (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq_inl _)
      (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq_inl _) k
  rw [show z (W.gAdj (r, a')) = z' (W.gAdj (r, a')) from hEq_scr _, hR, hIn]
  exact h'.gAdj r a'

private lemma nodeBaseInv_of_agreeOff_nw (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    {z z' : Bits ι} (hag : AgreeOff W.nw z z') (h' : NodeBaseInv W z') : NodeBaseInv W z :=
  nodeBaseInv_of_agreeOff_nw4 W (fun v hv => hag v (fun ⟨x, hx⟩ => hv ⟨.inr (.inr x), hx⟩)) h'

private lemma nodeBaseInv_gSplitAdj (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    {Kc : Type*} {E : Matrix (Bits ι) Kc ℂ} (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    ∀ z k, (Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj) * E) z k ≠ 0 → NodeBaseInv W z := by
  intro z k hz
  rw [Circ.listOp_classical _ (gSplitAdj_classical W.gIn W.adj W.gAdj), Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hml := left_ne_zero_of_mul hy
  rw [mono_apply] at hml
  split_ifs at hml with hzy
  · subst hzy
    have hEy := hE y k (right_ne_zero_of_mul hy)
    have hOff : ∀ v, (∀ q, W.gAdj q ≠ v) →
        Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj) y v = y v :=
      (listFn_gSplitAdj W.gSplitDisj y (fun q => hEy.2.2 (.inl q))).2
    exact
      { gAdj := listFn_gSplitAdj_goodG W.gSplitDisj (fun _ _ => W.ne_of (by simp))
          (fun _ _ => W.ne_of (by simp)) y hEy.1 (fun q => hEy.2.2 (.inl q))
        res := fun τ d u β => (hOff (W.res τ d u β) (fun _ => W.ne_of (by simp))).trans (hEy.2.1 τ d u β)
        selAnc := fun s => (hOff (W.selAnc s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        gradeAnc := fun s => (hOff (W.gradeAnc s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wMode := fun k => (hOff (W.wMode k) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wSeed := fun i => (hOff (W.wSeed i) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wTSeed := fun t => (hOff (W.wTSeed t) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wEc := fun c => (hOff (W.wEc c) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wWork := fun q => (hOff (W.wWork q) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        wAcc := (hOff W.wAcc (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        tsE := (hOff W.tsE (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        tsAnc := fun a => (hOff (W.tsAnc a) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        colClean := fun a => (hOff (W.colAnc a) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _)
        callScr := fun s => (hOff (W.callScr s) (fun _ => W.ne_of (by simp))).trans (hEy.2.2 _) }
  · exact absurd rfl hml

private noncomputable def nodeHSelOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw4 (fun _ => HcG 4 (Unit ⊕ NW _ _ _ _))

private noncomputable def nodeSsfOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw4 (fun z => selOpG fun b : Bits (Fin 4) =>
    (if z W.en && Node.negB b then -1 else 1 : ℂ) •
      (if z W.en && Node.flagB b then (flagFlip : Op (Unit ⊕ NW _ _ _ _)) else 1))

private noncomputable def nodePreWOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then
      liftOp Prog.dN
        (if z W.adj then (CSF.fam l).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
         else (CSF.fam l).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)
    else 1

private noncomputable def nodePreGOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then (if z W.adj then (Prog.PhG : Op (NW _ _ _ _))ᴴ else Prog.XG) else 1

private noncomputable def nodePostGOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then (if z W.adj then (Prog.XG : Op (NW _ _ _ _)) else Prog.PhG) else 1

private noncomputable def nodePostWOp (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) : Op ι :=
  Colour.blk W.nw fun z =>
    if z W.en then
      liftOp Prog.dN
        (if z W.adj then ((CSF.fam l).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)ᴴ
         else ((CSF.fam l).V h (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1)ᴴ)
    else 1

private noncomputable def nodeStepSlot (hl : 4095 ≤ l)
    (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (τ : Fin (2 ^ Round.hcL l h)) : Op ι :=
  stepOpG W.adj W.en (colAtSlot l h τ)
    (fun z => Prog.pieceW4 (nodeChildU hl P W z) (colAtSlot l h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
    W.ts W.sig W.dat

private noncomputable def nodeRemPend (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (k : ℕ) : Op ι :=
  (((List.finRange (2 ^ Round.hcL l h)).drop k).map fun τ =>
    slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * slotPend W slotQ τ 2)).prod

private lemma listOp_preWalshGates_mul (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → NodeBaseInv W z) :
    Circ.listOp (preWalshGates CSF hl hh W P) * X = nodePreWOp W P * X := by
  have hfr : Circ.Frame (extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (preSeedTable P))
      (fun v =>
        (∀ d, W.walshPhi (.inl (.inr (.inr d))) ≠ v) ∧
        (∀ k, W.walshPhi (.inl (.inl k)) ≠ v) ∧
        (∀ t, W.walshPhi (.inr t) ≠ v)) :=
    (extRead_frame _ _ _ _ _ _ _).mono fun v hv => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
        exact ⟨fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp)⟩
  rw [preWalshGates, preWalshLoad, listOp_walshWordWrap_mul CSF hl hh W.walshPhi_injective
    W.en_ne_walshPhi false (extRead_classical _ _ _ _ _ _ _) hfr
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2)
    (fun z k hz => by
      have hB := hX z k hz
      refine ⟨hB.wMode, hB.wTSeed, fun i => ?_⟩
      have hfn := (listFn_extRead W.extReadWires (preSeedTable P) (z ∘ W.labR)
        (z ∘ Fin.snoc W.labIn W.adj) z (fun r a => hB.gAdj.symm_eq r a)
        hB.wEc hB.wWork hB.wAcc).1 i
      change Circ.listFn _ z (W.wSeed i) = _
      rw [hfn, hB.wSeed i, Bool.false_xor]
      have hinit : Fin.init (z ∘ Fin.snoc W.labIn W.adj) = z ∘ W.labIn := by
        funext j; simp [Fin.init]
      simp only [preSeedTable, Function.comp_apply, Fin.snoc_last, hinit])]
  congr 1
  unfold nodePreWOp
  rw [show (fun d => W.walshPhi (.inl (.inr (.inr d)))) = (fun d => W.nw (Prog.dN d)) from rfl,
    walshTargetOp_eq_blk_nw CSF W.nw_injective W.en false _]
  congr 1; funext z
  cases z W.en
  · rfl
  · cases z W.adj <;> rfl

private lemma listOp_postWalshGates_mul (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {Kc : Type*} (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → NodeBaseInv W z) :
    Circ.listOp (postWalshGates CSF hl hh W P) * X = nodePostWOp W P * X := by
  have hfr : Circ.Frame (extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (postSeedTable P))
      (fun v =>
        (∀ d, W.walshPhi (.inl (.inr (.inr d))) ≠ v) ∧
        (∀ k, W.walshPhi (.inl (.inl k)) ≠ v) ∧
        (∀ t, W.walshPhi (.inr t) ≠ v)) :=
    (extRead_frame _ _ _ _ _ _ _).mono fun v hv => by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;>
        exact ⟨fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp), fun _ => W.ne_of (by simp)⟩
  rw [postWalshGates, postWalshLoad, listOp_walshWordWrap_mul CSF hl hh W.walshPhi_injective
    W.en_ne_walshPhi true (extRead_classical _ _ _ _ _ _ _) hfr
    (fun z => if z W.adj then (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2
      else (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1)
    (fun z k hz => by
      have hB := hX z k hz
      refine ⟨hB.wMode, hB.wTSeed, fun i => ?_⟩
      have hfn := (listFn_extRead W.extReadWires (postSeedTable P) (z ∘ W.labR)
        (z ∘ Fin.snoc W.labIn W.adj) z (fun r a => hB.gAdj.symm_eq r a)
        hB.wEc hB.wWork hB.wAcc).1 i
      change Circ.listFn _ z (W.wSeed i) = _
      rw [hfn, hB.wSeed i, Bool.false_xor]
      have hinit : Fin.init (z ∘ Fin.snoc W.labIn W.adj) = z ∘ W.labIn := by
        funext j; simp [Fin.init]
      simp only [postSeedTable, Function.comp_apply, Fin.snoc_last, hinit])]
  congr 1
  unfold nodePostWOp
  rw [show (fun d => W.walshPhi (.inl (.inr (.inr d)))) = (fun d => W.nw (Prog.dN d)) from rfl,
    walshTargetOp_eq_blk_nw CSF W.nw_injective W.en true _]
  congr 1; funext z
  cases z W.en
  · rfl
  · cases z W.adj <;> rfl

private lemma nodeAssemble_preList_eval (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    Circ.listOp
      (gSplitAdj W.gIn W.adj W.gAdj ++
       revSwapPend W.adj W.resFlat ++
       Circ.hReg W.sel ++
       selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
       preWalshGates CSF hl hh W P ++
       preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)) *
      (pendAll W.lab W.resFlat
        (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E) =
    pendAll W.labAdj W.resFlat
      (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) *
      (nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * (nodeHSelOp W *
        (Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj) * E))))) := by
  let S := 2 ^ Round.hcL l h
  let Q0 := pendAll W.lab W.resFlat
    (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let Qrev := pendAll W.labAdj W.resFlat
    (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  let E1 : Matrix (Bits ι) Kc ℂ := Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj) * E
  have hE1_base : ∀ z k, E1 z k ≠ 0 → NodeBaseInv W z := nodeBaseInv_gSplitAdj W hE
  have hE1_hSel_base : ∀ z k, (nodeHSelOp W * E1) z k ≠ 0 → NodeBaseInv W z :=
    supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw4 W) hE1_base
  have hE1_ssf_base : ∀ z k, (nodeSsfOp W * (nodeHSelOp W * E1)) z k ≠ 0 → NodeBaseInv W z :=
    supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw4 W) hE1_hSel_base
  have hE1_preW_base : ∀ z k, (nodePreWOp W P * (nodeSsfOp W * (nodeHSelOp W * E1))) z k ≠ 0 →
      NodeBaseInv W z :=
    supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw W) hE1_ssf_base
  have hcomm_gSplit_Q0 : Commute (Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj)) Q0 := by
    apply comm_list_prod_right
    intro M hM
    simp only [List.mem_map] at hM
    obtain ⟨p, -, rfl⟩ := hM
    refine comm_listOp_pendOne (gSplitAdj_frame W.gIn W.adj W.gAdj) ?_ ?_ _
    · intro β hU
      rcases hU with ⟨q, hq⟩ | hq | ⟨q, hq⟩ <;> exact W.ne_of (by simp) hq
    · intro a hU
      obtain ⟨x, hx⟩ := W.lab_mem_inl a
      rw [hx] at hU
      rcases hU with ⟨q, hq⟩ | hq | ⟨q, hq⟩ <;> exact W.ne_of (by simp) hq
  have hcomm_list_Qrev : ∀ {gs : List (Gate ι)} {V : ι → Prop},
      Circ.Frame gs V → (∀ τ d u β, ¬V (W.res τ d u β)) →
      (∀ a, ¬V (W.labAdj a)) → Commute (Circ.listOp gs) Qrev := by
    intro gs V hfr hVres hVlab
    apply comm_list_prod_right
    intro M hM
    simp only [List.mem_map] at hM
    obtain ⟨p, -, rfl⟩ := hM
    exact comm_listOp_pendOne hfr (fun β => hVres _ _ _ β) hVlab _
  have hcomm_notTarget_Qrev : ∀ {gs : List (Gate ι)} {V : ι → Prop},
      Circ.Frame gs V → (∀ τ d u β, ¬V (W.res τ d u β)) →
      (∀ a, ∀ g ∈ gs, Gate.NotTarget (W.labAdj a) g) →
      Commute (Circ.listOp gs) Qrev := by
    intro gs V hfr hVres hNT
    apply comm_list_prod_right
    intro M hM
    simp only [List.mem_map] at hM
    obtain ⟨p, -, rfl⟩ := hM
    unfold pendOne
    let Qp : Bits (Fin (Lr + Lc + Lin + 1)) → Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2) :=
      fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
        (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2
    have hcH : Commute (Circ.listOp gs) (Circ.listOp (Circ.hReg (W.resFlat p.1 p.2))) :=
      listOp_comm_of_disjoint hfr (frame_hReg _) fun _ hv ⟨β, hβ⟩ => hVres _ _ _ β (hβ ▸ hv)
    have hcS : Commute (Circ.listOp gs) (selQ W.labAdj (W.resFlat p.1 p.2) Qp) := by
      show Circ.listOp gs * selQ W.labAdj (W.resFlat p.1 p.2) Qp =
        selQ W.labAdj (W.resFlat p.1 p.2) Qp * Circ.listOp gs
      ext z' z
      rw [selQ, mono_id_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h0 : Circ.listOp gs z' z = 0
      · simp [h0]
      · have hlab_eq : z' ∘ W.labAdj = z ∘ W.labAdj :=
          funext fun a => listOp_apply_of_notTarget (hNT a) h0
        have hres_eq : z' ∘ W.resFlat p.1 p.2 = z ∘ W.resFlat p.1 p.2 :=
          funext fun β => listOp_apply_of_notTarget
            (notTarget_of_frame hfr (hVres _ _ _ β)) h0
        simp only [hlab_eq, hres_eq]
        exact mul_comm _ _
    exact hcS.mul_right hcH
  have hNT_extRead : ∀ (tb : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin (Lin + 1)) →
      Bits (Fin ((CSF.fam l).r h))) (a : Fin (Lr + Lc + Lin + 1)),
      ∀ g ∈ extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb,
        Gate.NotTarget (W.labAdj a) g := by
    intro tb a
    obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
    have hnot : ∀ g ∈ extReadFwd W.gAdj W.labC W.wEc W.wWork W.wAcc tb,
        Gate.NotTarget (W.labAdj a) g := by
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · have hdec : ∀ (k : ℕ) (x0 : Fin k → ι) (e0 : Bits (Fin k) → ι),
            (∀ c, e0 c ≠ W.labAdj a) → ∀ gt ∈ Circ.decoder k x0 e0, Gate.NotTarget (W.labAdj a) gt := by
          intro k
          induction k with
          | zero =>
            intro x0 e0 he0 gt hgt
            simp only [Circ.decoder, List.mem_singleton] at hgt; subst hgt
            exact he0 _
          | succ k ih =>
            intro x0 e0 he0 gt hgt
            simp only [Circ.decoder, List.mem_append, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false] at hgt
            rcases hgt with hgt | ⟨b, -, rfl | rfl⟩
            · exact ih _ _ (fun b => he0 _) gt hgt
            · exact he0 _
            · exact he0 _
        exact hdec Lc W.labC W.wEc (fun c => by rw [hx]; exact W.ne_of (by simp)) g hg
      · have hfr_dfs := dfsLinMap_frame (W.gAdj ∘ eIn Lr (Lin + 1))
          (W.wWork ∘ eOut Lc ((CSF.fam l).r h)) W.wAcc (extMat tb)
        exact notTarget_of_frame hfr_dfs (by
          rw [hx]; rintro (⟨_, h'⟩ | ⟨_, h'⟩ | h') <;> exact W.ne_of (by simp) h') g hg
    have hctrl : ∀ g ∈ ctrlXor W.wEc W.wWork W.wSeed, Gate.NotTarget (W.labAdj a) g := by
      intro g hg
      simp only [ctrlXor, ctrlXorTriples, List.mem_map, List.mem_flatMap, List.mem_finRange,
        true_and] at hg
      obtain ⟨_, ⟨_, -, _, rfl⟩, rfl⟩ := hg
      rw [hx]; exact W.ne_of (by simp)
    exact notTarget_append (notTarget_append hnot hctrl) (notTarget_reverse hnot)
  have hcomm_hSel_Qrev : Commute (Circ.listOp (Circ.hReg W.sel)) Qrev :=
    hcomm_list_Qrev (frame_hReg W.sel) (fun _ _ _ _ ⟨_, h'⟩ => W.ne_of (by simp) h')
      (fun a ⟨s, hs⟩ => W.labAdj_ne_nw4 a (.inl s) hs.symm)
  have hcomm_ssf_Qrev : Commute (Circ.listOp (selSignFlagG W.en W.sel W.flag4
      (W.selAnc 0) (W.selAnc 1) (W.selAnc 2))) Qrev :=
    hcomm_list_Qrev (selSignFlagG_frame _ _ _ _ _ _)
      (fun _ _ _ _ h' => by
        rcases h' with h' | ⟨_, h'⟩ | h' | h' | h' | h' <;> exact W.ne_of (by simp) h'.symm)
      (fun a h' => by
        rcases h' with h' | ⟨_, h'⟩ | h' | h' | h' | h'
        · exact W.labAdj_ne_en a h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h'
        · obtain ⟨x, hx⟩ := W.labAdj_mem_inl a; rw [hx] at h'; exact W.ne_of (by simp) h')
  have hcomm_preW_Qrev : Commute (Circ.listOp (preWalshGates CSF hl hh W P)) Qrev := by
    refine hcomm_notTarget_Qrev (walshWordWrap_frame CSF hl hh W.walshPhi W.en false
      (extRead_frame _ _ _ _ _ _ _)) ?_ ?_
    · intro τ d u β hV
      rcases hV with h' | ⟨x, hx⟩ | h'
      · exact W.ne_of (by simp) h'.symm
      · rcases x with ((k | (i | c)) | t) <;> exact W.ne_of (by simp) hx
      · rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | h' | ⟨_, h'⟩ <;>
          first | exact W.ne_of (by simp) h' | exact W.ne_of (by simp) h'.symm
    · intro a
      obtain ⟨x, hx⟩ := W.labAdj_mem_inl a
      have hcm : ∀ g ∈ [Gate.cnot W.en (W.walshPhi (.inl (.inl 0)))],
          Gate.NotTarget (W.labAdj a) g := by
        intro g hg; simp only [List.mem_singleton] at hg; subst hg
        rw [hx]; exact W.ne_of (by simp)
      have hgates : ∀ g ∈ (CSF.gates hl h hh).map (Gate.map W.walshPhi),
          Gate.NotTarget (W.labAdj a) g := by
        refine notTarget_of_frame (U := fun v => ∃ y, W.walshPhi y = v) (fun g hg v hv => ?_) (by
          rintro ⟨y, hy⟩
          rw [hx] at hy
          rcases y with ((k | (i | c)) | t) <;> exact W.ne_of (by simp) hy)
        simp only [List.mem_map] at hg
        obtain ⟨g0, -, rfl⟩ := hg
        cases g0 <;> simp only [Gate.map, Gate.wires, List.mem_cons, List.not_mem_nil,
          or_false] at hv <;> rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      exact notTarget_append (notTarget_append (notTarget_append (notTarget_append hcm
        (hNT_extRead _ a)) hgates) (notTarget_reverse (hNT_extRead _ a))) hcm
  have hQrev_pres_gradeAnc : ∀ (X : Matrix (Bits ι) Kc ℂ),
      (∀ z k, X z k ≠ 0 → NodeBaseInv W z) →
      ∀ z k, (Qrev * X) z k ≠ 0 → z (W.gradeAnc 0) = false ∧ z (W.gradeAnc 1) = false := by
    intro X hX
    have haux : ∀ (L : List (Fin S × Fin (3 * Kper))),
        ∀ z k, ((L.map fun p => pendOne W.labAdj (W.resFlat p.1 p.2)
          (fun x => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then p.1.rev else p.1)
            (finProdFinEquiv.symm p.2).1 (finProdFinEquiv.symm p.2).2)).prod * X) z k ≠ 0 →
        z (W.gradeAnc 0) = false ∧ z (W.gradeAnc 1) = false := by
      intro L
      induction L with
      | nil =>
        intro z k hz
        simp only [List.map_nil, List.prod_nil, Matrix.one_mul] at hz
        have hB := hX z k hz
        exact ⟨hB.gradeAnc 0, hB.gradeAnc 1⟩
      | cons p L ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
        rw [pendOne_eq_blk (fun β₁ β₂ h => (W.resFlat_injective p.1 p.2 β₁ p.1 p.2 β₂ h).2.2)
          (fun a β => W.labAdj_ne_res a p.1 _ _ β)]
        exact supp_blk_mul (fun z z' hag h' =>
          ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
           by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2⟩) ih
    exact haux _
  have hcomm_preGOp_Qrev : Commute (nodePreGOp W) Qrev := by
    apply comm_list_prod_right
    intro M hM
    simp only [List.mem_map] at hM
    obtain ⟨p, -, rfl⟩ := hM
    refine comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.resFlat_injective p.1 p.2 β₁ p.1 p.2 β₂ h).2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a p.1 _ _ β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (fun z v => by
        have h1 : Function.extend (W.resFlat p.1 p.2) v z W.en = z W.en :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        have h2 : Function.extend (W.resFlat p.1 p.2) v z W.adj = z W.adj :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        simp only [h1, h2]) _
  change Circ.listOp _ * (Q0 * E) = Qrev * (nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * (nodeHSelOp W * E1))))
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Circ.listOp (gSplitAdj _ _ _)) Q0 E, hcomm_gSplit_Q0.eq,
    Matrix.mul_assoc Q0]
  change _ * (_ * (_ * (_ * (_ * (Q0 * E1))))) = _
  dsimp only [Q0]
  rw [listOp_revSwapPend_pendAll (adj := W.adj) W.resFlat_injective
    (fun _ _ _ => W.ne_of (by simp)) W.lab_ne_resFlat _ (fun z k hz i j β =>
      (hE1_base z k hz).res i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 β)]
  change _ * (_ * (_ * (_ * (Qrev * E1)))) = _
  rw [← Matrix.mul_assoc (Circ.listOp (Circ.hReg W.sel)) Qrev E1, hcomm_hSel_Qrev.eq,
    Matrix.mul_assoc Qrev,
    show Circ.listOp (Circ.hReg W.sel) = nodeHSelOp W from listOp_hReg_sel_eq_blk_nw4 W.nw4_injective]
  rw [← Matrix.mul_assoc (Circ.listOp (selSignFlagG _ _ _ _ _ _)) Qrev, hcomm_ssf_Qrev.eq,
    Matrix.mul_assoc Qrev,
    listOp_selSignFlagG_mul W.selSignWires (fun z k hz =>
      ⟨(hE1_hSel_base z k hz).selAnc 0, (hE1_hSel_base z k hz).selAnc 1,
       (hE1_hSel_base z k hz).selAnc 2⟩),
    show selSignFlagOp W.en W.sel W.flag4 = nodeSsfOp W from
      selSignFlagOp_eq_blk_nw4 W.nw4_injective (fun _ => W.ne_of (by simp))]
  change _ * (_ * (Qrev * (nodeSsfOp W * (nodeHSelOp W * E1)))) = _
  rw [← Matrix.mul_assoc (Circ.listOp (preWalshGates _ _ _ _ _)) Qrev, hcomm_preW_Qrev.eq,
    Matrix.mul_assoc Qrev, listOp_preWalshGates_mul W P _ hE1_ssf_base]
  rw [listOp_preGradeG_mul W.gradeWires (hQrev_pres_gradeAnc _ hE1_preW_base),
    show W.grade = W.nw Prog.gN from rfl, preGradeOp_eq_blk_nw W.nw_injective,
    show (Colour.blk W.nw fun z => if z W.en then (if z W.adj then (Prog.PhG : Op (NW _ _ _ _))ᴴ else Prog.XG) else 1) =
      nodePreGOp W from rfl,
    ← Matrix.mul_assoc (nodePreGOp W) Qrev, hcomm_preGOp_Qrev.eq, Matrix.mul_assoc Qrev]

private lemma nodeAssemble_done_base (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {Kc : Type*} {X : Matrix (Bits ι) Kc ℂ} (hX : ∀ z c, X z c ≠ 0 → NodeBaseInv W z)
    (k : ℕ) :
    ∀ z c, (prefixProd (nodeStepSlot hl W P) k * X) z c ≠ 0 → NodeBaseInv W z := by
  induction k with
  | zero =>
    simp only [prefixProd, Matrix.one_mul]
    exact hX
  | succ k ih =>
    simp only [prefixProd]
    split_ifs with hk
    · rw [Matrix.mul_assoc]
      have heq : nodeStepSlot hl W P ⟨k, hk⟩ = Colour.blk W.nw (fun z =>
          Node.stepEG (Prog.kap (colAtSlot l h ⟨k, hk⟩ (z W.adj)))
            (Prog.pieceW4 (nodeChildU hl P W z) (colAtSlot l h ⟨k, hk⟩ (z W.adj))
              (Node.σOf (z ∘ W.sel)))
            (z W.adj) (z W.en)) := by
        unfold nodeStepSlot stepOpG; rw [← W.nw_eq_sumElim]
      rw [heq]
      exact supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw W) ih
    · exact ih

private lemma nodeAssemble_remPend_pres (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {Kc : Type*} (L : List (Fin (2 ^ Round.hcL l h))) (P0 : Bits ι → Prop)
    (hP0 : ∀ τ ∈ L, ∀ d u z z', AgreeOff (W.res τ d u) z z' → P0 z' → P0 z)
    (X : Matrix (Bits ι) Kc ℂ) (hX : ∀ z c, X z c ≠ 0 → P0 z) :
    ∀ z c, (((L.map fun τ =>
      slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * slotPend W slotQ τ 2)).prod) * X) z c ≠ 0 →
      P0 z := by
  have hsp : ∀ τ d, (∀ u z z', AgreeOff (W.res τ d u) z z' → P0 z' → P0 z) →
      ∀ (Y : Matrix (Bits ι) Kc ℂ), (∀ z c, Y z c ≠ 0 → P0 z) →
      ∀ z c, (slotPend W slotQ τ d * Y) z c ≠ 0 → P0 z := by
    intro τ d hτ Y hY
    unfold slotPend
    generalize List.finRange Kper = Us
    induction Us with
    | nil => simpa using hY
    | cons u Us ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rw [pendOne_eq_blk (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
        (fun a β => W.labAdj_ne_res a τ d u β)]
      exact supp_blk_mul (hτ u) ih
  induction L with
  | nil => simpa using hX
  | cons τ L ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    exact hsp τ 0 (hP0 τ List.mem_cons_self 0) _
      (hsp τ 1 (hP0 τ List.mem_cons_self 1) _
        (hsp τ 2 (hP0 τ List.mem_cons_self 2) _
          (ih (fun τ' hτ' => hP0 τ' (List.mem_cons_of_mem _ hτ')))))

private lemma nodeAssemble_comm_nw_rem (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    (A : Bits ι → Op (NW _ _ _ _))
    (hA : ∀ τ d u, Colour.ReadsOff (W.res τ d u) A)
    (L : List (Fin (2 ^ Round.hcL l h))) :
    Commute (Colour.blk W.nw A)
      ((L.map fun τ => slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * slotPend W slotQ τ 2)).prod) := by
  apply comm_list_prod_right
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨τ, -, rfl⟩ := hM
  have hsd : ∀ d : Fin 3, Commute (Colour.blk W.nw A) (slotPend W slotQ τ d) := fun d => by
    apply comm_list_prod_right
    intro N hN
    simp only [List.mem_map] at hN
    obtain ⟨u, -, rfl⟩ := hN
    exact comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a τ d u β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (hA τ d u) _
  exact (hsd 0).mul_right ((hsd 1).mul_right (hsd 2))

private lemma nodeAssemble_loop_step (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {mCall : ℕ} {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι}
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3),
      CallSpec W.colWires (nodeChildU hl P W) (colAtSlot l h τ)
        (slotPend W slotQ τ d) (SlotAdm W τ d) (teleWeights mCall) (cCall τ d) Kc)
    (E2 : Matrix (Bits ι) Kc ℂ) (hE2 : ∀ z c, E2 z c ≠ 0 → NodeBaseInv W z)
    (τ : Fin (2 ^ Round.hcL l h)) :
    RecordsAre
      (timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ)))
      (nodeRemPend W slotQ τ.val * (prefixProd (nodeStepSlot hl W P) τ.val * E2))
      (nodeRemPend W slotQ (τ.val + 1) * (prefixProd (nodeStepSlot hl W P) (τ.val + 1) * E2))
      (1 : Matrix Kc Kc ℂ) (teleWeights (3 * mCall)) := by
  let S := 2 ^ Round.hcL l h
  let U := nodeChildU hl P W
  have hdrop : (List.finRange (2 ^ Round.hcL l h)).drop τ.val =
      τ :: (List.finRange (2 ^ Round.hcL l h)).drop (τ.val + 1) := by
    have hlen : τ.val < (List.finRange (2 ^ Round.hcL l h)).length := by simp [τ.isLt]
    rw [List.drop_eq_getElem_cons hlen]
    simp
  have hrem_split : nodeRemPend W slotQ τ.val =
      slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 *
        (slotPend W slotQ τ 2 * nodeRemPend W slotQ (τ.val + 1))) := by
    simp only [nodeRemPend, hdrop, List.map_cons, List.prod_cons, Matrix.mul_assoc]
  have hdone_base := nodeAssemble_done_base W P hE2
  have hts_supp : ∀ z c,
      (nodeRemPend W slotQ τ.val * (prefixProd (nodeStepSlot hl W P) τ.val * E2)) z c ≠ 0 →
      z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false :=
    nodeAssemble_remPend_pres W slotQ ((List.finRange S).drop τ.val)
      (fun z => z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false)
      (fun τ' _ d u z z' hag h' =>
        ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
         fun a => by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2 a⟩)
      _ (fun z c hz => ⟨(hdone_base τ.val z c hz).tsE, (hdone_base τ.val z c hz).tsAnc⟩)
  let E_out : Matrix (Bits ι) Kc ℂ :=
    nodeRemPend W slotQ (τ.val + 1) * (prefixProd (nodeStepSlot hl W P) τ.val * E2)
  have hE_out_ts : ∀ z c, E_out z c ≠ 0 → z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false :=
    nodeAssemble_remPend_pres W slotQ ((List.finRange S).drop (τ.val + 1))
      (fun z => z W.tsE = false ∧ ∀ a, z (W.tsAnc a) = false)
      (fun τ' _ d u z z' hag h' =>
        ⟨by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.1,
         fun a => by rw [hag _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)]; exact h'.2 a⟩)
      _ (fun z c hz => ⟨(hdone_base τ.val z c hz).tsE, (hdone_base τ.val z c hz).tsAnc⟩)
  have hcomm_preTs_slot : ∀ d : Fin 3,
      Commute (preTsOp W.adj W.en (colAtSlot l h τ) W.ts W.sig W.dat) (slotPend W slotQ τ d) := by
    intro d
    unfold preTsOp
    rw [← W.nw_eq_sumElim]
    apply comm_list_prod_right
    intro N hN
    simp only [List.mem_map] at hN
    obtain ⟨u, -, rfl⟩ := hN
    refine comm_blk_pendOne W.nw_injective
      (fun β₁ β₂ h => (W.res_injective τ d u β₁ τ d u β₂ h).2.2.2)
      (fun _ _ => W.ne_of (by simp))
      (fun a β => W.labAdj_ne_res a τ d u β)
      (fun a x => W.labAdj_ne_nw4 a (.inr (.inr x)))
      (fun z v => by
        have h1 : Function.extend (W.res τ d u) v z W.en = z W.en :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        have h2 : Function.extend (W.res τ d u) v z W.adj = z W.adj :=
          Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
        simp only [h1, h2]) _
  have hMid_in : preTsOp W.adj W.en (colAtSlot l h τ) W.ts W.sig W.dat *
      (nodeRemPend W slotQ τ.val * (prefixProd (nodeStepSlot hl W P) τ.val * E2)) =
      slotPend W slotQ τ 0 * (slotPend W slotQ τ 1 * (slotPend W slotQ τ 2 *
        (preTsOp W.adj W.en (colAtSlot l h τ) W.ts W.sig W.dat * E_out))) := by
    rw [hrem_split]
    simp only [E_out, ← Matrix.mul_assoc]
    rw [(hcomm_preTs_slot 0).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (preTsOp _ _ _ _ _ _) (slotPend W slotQ τ 1), (hcomm_preTs_slot 1).eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (preTsOp _ _ _ _ _ _) (slotPend W slotQ τ 2), (hcomm_preTs_slot 2).eq]
    simp only [Matrix.mul_assoc]
  have hPreTs_out_supp : ∀ z c,
      (preTsOp W.adj W.en (colAtSlot l h τ) W.ts W.sig W.dat * E_out) z c ≠ 0 →
      W.colWires.CleanLocal z ∧ ∀ d : Fin 3, SlotAdm W τ d z := by
    have hInv_Eout : ∀ z c, E_out z c ≠ 0 →
        W.colWires.CleanLocal z ∧ ∀ d : Fin 3, SlotAdm W τ d z := by
      refine nodeAssemble_remPend_pres W slotQ ((List.finRange S).drop (τ.val + 1))
        (fun z => W.colWires.CleanLocal z ∧ ∀ d : Fin 3, SlotAdm W τ d z)
        (fun τ' hτ' d' u' z z' hag ⟨hcl, hadm⟩ => ?_)
        _ (fun z c hz => by
          have hB := hdone_base τ.val z c hz
          exact ⟨hB.colClean, fun d => ⟨hB.gAdj, hB.callScr, fun u β => hB.res τ d u β⟩⟩)
      have hne : τ' ≠ τ := by
        have hmem := (List.mem_iff_getElem).1 hτ'
        obtain ⟨i, hi, rfl⟩ := hmem
        intro heq
        have hv := congrArg Fin.val heq
        simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast, Fin.val_mk] at hv
        omega
      have hEq : ∀ v, (∀ β, W.res τ' d' u' β ≠ v) → z v = z' v := fun v hv =>
        hag v (fun ⟨β, hβ⟩ => hv β hβ)
      refine ⟨fun a => by rw [W.colWires_anc, hEq (W.colAnc a) (fun _ => W.ne_of (by simp))]; exact hcl a,
        fun d => ?_⟩
      refine ⟨?_, fun s => by rw [hEq (W.callScr s) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.1 s,
        fun u β => by
          rw [hEq (W.res τ d u β) (fun β' h => hne (W.res_injective _ _ _ _ _ _ _ _ h).1)]
          exact (hadm d).2.2 u β⟩
      intro r a'
      have hR : z ∘ W.labR = z' ∘ W.labR :=
        funext fun i => hEq (W.labR i) (fun _ => W.ne_of (by simp))
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq W.adj (fun _ => W.ne_of (by simp)))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq (W.labIn j) (fun _ => W.ne_of (by simp))) k
      rw [hEq (W.gAdj (r, a')) (fun _ => W.ne_of (by simp)), hR, hIn]
      exact (hadm d).1 r a'
    unfold preTsOp
    rw [← W.nw_eq_sumElim]
    refine supp_blk_mul (fun z z' hag ⟨hcl, hadm⟩ => ?_) hInv_Eout
    have hEq : ∀ v, (∀ x, W.nw x ≠ v) → z v = z' v := fun v hv => hag v (fun ⟨x, hx⟩ => hv x hx)
    refine ⟨fun a => by rw [W.colWires_anc, hEq (W.colAnc a) (fun _ => W.ne_of (by simp))]; exact hcl a,
      fun d => ?_⟩
    refine ⟨?_, fun s => by rw [hEq (W.callScr s) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.1 s,
      fun u β => by rw [hEq (W.res τ d u β) (fun _ => W.ne_of (by simp))]; exact (hadm d).2.2 u β⟩
    intro r a'
    have hR : z ∘ W.labR = z' ∘ W.labR :=
      funext fun i => hEq (W.labR i) (fun _ => W.ne_of (by simp))
    have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
      funext fun k => Fin.lastCases
        (by simp only [Function.comp_apply, Fin.snoc_last]; exact hEq W.adj (fun _ => W.ne_of (by simp)))
        (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hEq (W.labIn j) (fun _ => W.ne_of (by simp))) k
    rw [hEq (W.gAdj (r, a')) (fun _ => W.ne_of (by simp)), hR, hIn]
    exact (hadm d).1 r a'
  have hColRec := records_colourStepG_teleWeights (W := W.colWires)
    (U := U)
    (hU_mut := fun z z' hzz => by
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      have hC : z ∘ W.labC = z' ∘ W.labC := funext fun j => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      have hIn : z ∘ W.labIn = z' ∘ W.labIn := funext fun k => hzz _ (by
        rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha)
      funext p r; simp only [U, nodeChildU, hR, hC, hIn])
    (hU_uni := fun z p r => Round.decU_mem_unitaryGroup hl h _)
    (hPrep := prepLG_spec W.colWires (colAtSlot l h τ))
    (hCol := colQG_spec W.colWires (colAtSlot l h τ))
    (hChMd := chMdG_spec W.colWires)
    (Res := fun d v => ∃ u β, W.res τ d u β = v)
    (hRes_disj := fun d v ⟨u, β, hvu⟩ ⟨x, hx⟩ => by
      rcases x with (((s | i) | n) | a)
      · exact W.ne_of (by simp) (hx.trans hvu.symm)
      · fin_cases i <;> exact W.ne_of (by simp) (hx.trans hvu.symm)
      · rcases n with w | c <;> exact W.ne_of (by simp) (hx.trans hvu.symm)
      · exact W.ne_of (by simp) (hx.trans hvu.symm))
    (hU_res := fun d z z' hzz => by
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hC : z ∘ W.labC = z' ∘ W.labC := funext fun j => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hIn : z ∘ W.labIn = z' ∘ W.labIn := funext fun k => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      funext p r; simp only [U, nodeChildU, hR, hC, hIn])
    (hP := fun d => slotPend_isPending W slotQ τ d)
    (hAdm_mut := fun d z z' hzz => by
      have hnm : ∀ x, ¬W.colWires.Mut (W.e (.inl x)) := by
        intro x; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_gAdj : ∀ q, ¬W.colWires.Mut (W.gAdj q) := by
        intro q; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_scr : ∀ s, ¬W.colWires.Mut (W.callScr s) := by
        intro s; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hnm_res : ∀ u β, ¬W.colWires.Mut (W.res τ d u β) := by
        intro u β; rintro (⟨y, hy⟩ | ⟨a, ha⟩)
        · rcases y with w | c <;> exact W.ne_of (by simp) hy
        · exact W.ne_of (by simp) ha
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (hnm _)
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hzz _ (hnm _))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hzz _ (hnm _)) k
      apply propext
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall₂_congr fun r a' => by rw [hzz _ (hnm_gAdj _), hR, hIn]
      · refine forall_congr' fun s => by rw [hzz _ (hnm_scr s)]
      · refine forall₂_congr fun u β => by rw [hzz _ (hnm_res u β)])
    (hAdm_res := fun d d' hlt z z' hzz => by
      have hne : d' ≠ d := ne_of_gt hlt
      have hR : z ∘ W.labR = z' ∘ W.labR := funext fun i => hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')
      have hIn : z ∘ Fin.snoc W.labIn W.adj = z' ∘ Fin.snoc W.labIn W.adj :=
        funext fun k => Fin.lastCases
          (by simp only [Function.comp_apply, Fin.snoc_last]; exact hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h'))
          (fun j => by simp only [Function.comp_apply, Fin.snoc_castSucc]; exact hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')) k
      apply propext
      refine and_congr ?_ (and_congr ?_ ?_)
      · refine forall₂_congr fun r a' => by rw [hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h'), hR, hIn]
      · refine forall_congr' fun s => by rw [hzz _ (fun ⟨_, _, h'⟩ => W.ne_of (by simp) h')]
      · refine forall₂_congr fun u β => by
          rw [hzz _ (fun ⟨u', β', h'⟩ => hne (W.res_injective _ _ _ _ _ _ _ _ h').2.1)])
    (hCall := hCall τ)
    (E := preTsOp W.adj W.en (colAtSlot l h τ) W.ts W.sig W.dat * E_out)
    (hE := hPreTs_out_supp)
  rw [show mCall + mCall + mCall = 3 * mCall by omega] at hColRec
  rw [← hMid_in] at hColRec
  have hSlot := records_timeSlotG_pieceW4 W.timeSlotDisj U (fun z => Node.σOf (z ∘ W.sel))
    (hU := fun z v => by
      have hR : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labR = z ∘ W.labR :=
        funext fun i => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      have hC : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labC = z ∘ W.labC :=
        funext fun j => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      have hIn : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.labIn = z ∘ W.labIn :=
        funext fun k => Function.extend_apply' _ _ _ (by rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact W.ne_of (by simp) hx)
      funext p r; simp only [U, nodeChildU, hR, hC, hIn])
    (hσ := fun z v => by
      have hsel : Function.extend (Sum.elim W.ts (Sum.elim W.sig W.dat)) v z ∘ W.sel = z ∘ W.sel :=
        funext fun s => Function.extend_apply' _ _ _ (by
          rw [← W.nw_eq_sumElim]; rintro ⟨x, hx⟩; exact absurd (W.nw4_injective hx) (by simp))
      simp only [hsel])
    hts_supp hE_out_ts hColRec
  refine hSlot.congr_out ?_
  simp only [Matrix.mul_one, E_out]
  have hcomm_step : Commute (nodeStepSlot hl W P τ) (nodeRemPend W slotQ (τ.val + 1)) := by
    have heq : nodeStepSlot hl W P τ = Colour.blk W.nw (fun z =>
        Node.stepEG (Prog.kap (colAtSlot l h τ (z W.adj)))
          (Prog.pieceW4 (U z) (colAtSlot l h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
          (z W.adj) (z W.en)) := by
      unfold nodeStepSlot stepOpG; rw [← W.nw_eq_sumElim]
    rw [heq]
    refine nodeAssemble_comm_nw_rem W slotQ _ (fun τ' d' u' z v => ?_) _
    have h1 : Function.extend (W.res τ' d' u') v z W.adj = z W.adj :=
      Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h2 : Function.extend (W.res τ' d' u') v z W.en = z W.en :=
      Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h3 : Function.extend (W.res τ' d' u') v z ∘ W.sel = z ∘ W.sel :=
      funext fun s => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
    have h4 : U (Function.extend (W.res τ' d' u') v z) = U z := by
      have hR : Function.extend (W.res τ' d' u') v z ∘ W.labR = z ∘ W.labR :=
        funext fun i => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      have hC : Function.extend (W.res τ' d' u') v z ∘ W.labC = z ∘ W.labC :=
        funext fun j => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      have hIn : Function.extend (W.res τ' d' u') v z ∘ W.labIn = z ∘ W.labIn :=
        funext fun k => Function.extend_apply' _ _ _ (fun ⟨β, hβ⟩ => W.ne_of (by simp) hβ)
      funext p r; simp only [U, nodeChildU, hR, hC, hIn]
    simp only [h1, h2, h3, h4]
  change nodeStepSlot hl W P τ *
      (nodeRemPend W slotQ (τ.val + 1) * (prefixProd (nodeStepSlot hl W P) τ.val * E2)) =
    nodeRemPend W slotQ (τ.val + 1) * (prefixProd (nodeStepSlot hl W P) (τ.val + 1) * E2)
  rw [← Matrix.mul_assoc (nodeStepSlot hl W P τ), hcomm_step.eq,
    Matrix.mul_assoc (nodeRemPend W slotQ (τ.val + 1))]
  simp only [prefixProd, dif_pos τ.isLt, Matrix.mul_assoc]

private lemma nodeAssemble_full_op (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1)) :
    nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W *
      (prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) *
        (nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * nodeHSelOp W)))))) =
    Colour.blk W.targ (fun z =>
      execOp (Round.decU hl (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
        (z W.adj) (z W.en)) := by
  let S := 2 ^ Round.hcL l h
  let cs := (Sec2.colList (Round.hcL l h)).reverse
  let U := nodeChildU hl P W
  let sV : Bits ι → Bits (Fin ((CSF.fam l).r h)) :=
    fun z => (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.1
  let sW : Bits ι → Bits (Fin ((CSF.fam l).r h)) :=
    fun z => (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)).1.2
  have hts_blk : prefixProd (nodeStepSlot hl W P) S =
      Colour.blk W.nw (fun z =>
        execOp (tsProd (Node.tsListG4 cs (U z) (Node.σOf (z ∘ W.sel)))) (z W.adj) (z W.en)) := by
    rw [prefixProd_eq_tprod]
    have hstep_eq : nodeStepSlot hl W P = fun τ => Colour.blk W.nw (fun z =>
        Node.stepEG (Prog.kap (colAtSlot l h τ (z W.adj)))
          (Prog.pieceW4 (U z) (colAtSlot l h τ (z W.adj)) (Node.σOf (z ∘ W.sel)))
          (z W.adj) (z W.en)) := by
      funext τ; unfold nodeStepSlot stepOpG; rw [← W.nw_eq_sumElim]
    rw [hstep_eq, tprod_blk W.nw_injective]
    · congr 1; funext z
      rw [Node.execOp_tsListG4_eq cs (U z) (Node.σOf (z ∘ W.sel)) (z W.adj) (z W.en),
        Node.tprod_castG (length_colList_rev (Round.hcL l h))]
      rfl
    · intro τ z v
      have h1 : Function.extend W.nw v z W.adj = z W.adj :=
        Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
      have h2 : Function.extend W.nw v z W.en = z W.en :=
        Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
      have h3 : Function.extend W.nw v z ∘ W.sel = z ∘ W.sel :=
        funext fun s => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => absurd (W.nw4_injective hx) (by simp))
      have h4 : U (Function.extend W.nw v z) = U z := by
        have hR : Function.extend W.nw v z ∘ W.labR = z ∘ W.labR :=
          funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        have hC : Function.extend W.nw v z ∘ W.labC = z ∘ W.labC :=
          funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        have hIn : Function.extend W.nw v z ∘ W.labIn = z ∘ W.labIn :=
          funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
        funext p r; simp only [U, nodeChildU, hR, hC, hIn]
      simp only [h1, h2, h3, h4]
  have hR_nw_adj : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z W.adj = z W.adj :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw_en : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z W.en = z W.en :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw_lab : ∀ (z : Bits ι) (v : Bits _),
      Function.extend W.nw v z ∘ W.labR = z ∘ W.labR ∧
      Function.extend W.nw v z ∘ W.labC = z ∘ W.labC ∧
      Function.extend W.nw v z ∘ W.labIn = z ∘ W.labIn := fun z v =>
    ⟨funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)⟩
  have hR_nw_U : ∀ (z : Bits ι) (v : Bits _), U (Function.extend W.nw v z) = U z := fun z v => by
    obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
    funext p r; simp only [U, nodeChildU, hR, hC, hIn]
  have hR_nw_sel : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw v z ∘ W.sel = z ∘ W.sel :=
    fun z v =>
      funext fun s => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => absurd (W.nw4_injective hx) (by simp))
  have hMid_op : nodePostWOp W P * nodePostGOp W * prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) *
      nodePreGOp W * nodePreWOp W P =
      Colour.blk W.nw (fun z =>
        execOp (Node.nodeOpG4 cs (U z) (Node.σOf (z ∘ W.sel))
          ((CSF.fam l).V h (sV z)) ((CSF.fam l).V h (sW z))) (z W.adj) (z W.en)) := by
    rw [show prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) =
        Colour.blk W.nw (fun z =>
          execOp (tsProd (Node.tsListG4 cs (U z) (Node.σOf (z ∘ W.sel)))) (z W.adj) (z W.en)) from hts_blk]
    unfold nodePostWOp nodePostGOp nodePreGOp nodePreWOp
    rw [blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn]),
      blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn]),
      blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn, hR_nw_U, hR_nw_sel]),
      blk_mul_blk W.nw_injective (fun z v => by
          obtain ⟨hR, hC, hIn⟩ := hR_nw_lab z v
          simp only [hR_nw_en, hR_nw_adj, hR, hC, hIn, hR_nw_U, hR_nw_sel])]
    congr 1; funext z
    rw [execOp_nodeOpG4_op]
  have hR_nw4_en : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw4 v z W.en = z W.en :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw4_adj : ∀ (z : Bits ι) (v : Bits _), Function.extend W.nw4 v z W.adj = z W.adj :=
    fun z v => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)
  have hR_nw4_lab : ∀ (z : Bits ι) (v : Bits _),
      Function.extend W.nw4 v z ∘ W.labR = z ∘ W.labR ∧
      Function.extend W.nw4 v z ∘ W.labC = z ∘ W.labC ∧
      Function.extend W.nw4 v z ∘ W.labIn = z ∘ W.labIn := fun z v =>
    ⟨funext fun i => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun j => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx),
     funext fun k => Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => W.ne_of (by simp) hx)⟩
  have hR_nw4_U : ∀ (z : Bits ι) (v : Bits _), U (Function.extend W.nw4 v z) = U z := fun z v => by
    obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
    funext p r; simp only [U, nodeChildU, hR, hC, hIn]
  have hassoc : nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W *
      (prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) *
        (nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * nodeHSelOp W)))))) =
      nodeHSelOp W * ((nodePostWOp W P * nodePostGOp W * prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) *
        nodePreGOp W * nodePreWOp W P) * nodeSsfOp W * nodeHSelOp W) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hMid_op, show W.nw = (fun x => W.nw4 (.inr (.inr x))) from rfl,
    show W.sel = (fun s => W.nw4 (.inl s)) from rfl, blk_nw_to_nw4 W.nw4_injective
    (fun z b => execOp (Node.nodeOpG4 cs (U z) (Node.σOf b)
      ((CSF.fam l).V h (sV z)) ((CSF.fam l).V h (sW z))) (z W.adj) (z W.en))]
  unfold nodeHSelOp nodeSsfOp
  rw [blk_mul_blk W.nw4_injective (fun z v => by
        obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
        simp only [hR_nw4_en, hR_nw4_adj, sV, sW, hR, hC, hIn, hR_nw4_U]),
    blk_mul_blk W.nw4_injective (fun z v => by
        obtain ⟨hR, hC, hIn⟩ := hR_nw4_lab z v
        simp only [hR_nw4_en, hR_nw4_adj, sV, sW, hR, hC, hIn, hR_nw4_U]),
    blk_mul_blk W.nw4_injective (Colour.readsOff_const _)]
  have hnw4_eq : W.nw4 = W.targ ∘ Round.eN4 h := rfl
  rw [hnw4_eq, blk_comp_eq_liftOp W.targ_injective (Round.eN4 h).injective]
  congr 1; funext z
  rw [Round.decU, execOp_liftOp (Round.eN4 h).injective]
  congr 1
  rw [← Node.nodeG4'_colList, Node.nodeG4', Node.execOp_sandwich, selectOp_eq_selOpG]
  rw [← Matrix.mul_assoc, selOpG_mul]
  congr 2
  refine congrArg selOpG (funext fun b => ?_)
  rw [Node.execOp_selBr, Matrix.mul_smul]
  congr 1
  split_ifs
  · exact (Node.flagFlip_comm _).symm
  · rw [Matrix.mul_one, Matrix.one_mul]; rfl

/-- **Main record theorem for `nodeAssemble`**:
consumes the `2 ^ hcL l h` slots of `3 * Kper` pending phase states on `W.resFlat` and applies
`Colour.blk W.targ (fun z => execOp (Round.decU hl (h + 1) (P ...)) (z W.adj) (z W.en))`
to arbitrary supported input `E : Matrix (Bits ι) Kc ℂ`, with exact record weights
`teleWeights (3 * 2 ^ Round.hcL l h * mCall)`. -/
theorem records_nodeAssemble (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    (slotQ : Bits (Fin (Lr + Lc + Lin)) → Fin (2 ^ Round.hcL l h) → Fin 3 → Fin Kper →
      Matrix (Fin (wP + wP)) (Fin (wP + wP)) (ZMod 2))
    {mCall : ℕ} {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι}
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hCall : ∀ (τ : Fin (2 ^ Round.hcL l h)) (d : Fin 3),
      CallSpec W.colWires (nodeChildU hl P W) (colAtSlot l h τ)
        (slotPend W slotQ τ d) (SlotAdm W τ d) (teleWeights mCall) (cCall τ d) Kc)
    (E : Matrix (Bits ι) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → W.Good z) :
    RecordsAre (nodeAssemble CSF hl hh W P cCall)
      (pendAll W.lab W.resFlat
        (fun u τ k => slotQ u τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E)
      (Colour.blk W.targ (fun z =>
        execOp (Round.decU hl (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
          (z W.adj) (z W.en)) * E)
      (1 : Matrix Kc Kc ℂ) (teleWeights (3 * 2 ^ Round.hcL l h * mCall)) := by
  let S := 2 ^ Round.hcL l h
  let E1 : Matrix (Bits ι) Kc ℂ := Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj) * E
  let E2 : Matrix (Bits ι) Kc ℂ :=
    nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * (nodeHSelOp W * E1)))
  have hE2_base : ∀ z k, E2 z k ≠ 0 → NodeBaseInv W z :=
    supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw W)
      (supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw W)
        (supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw4 W)
          (supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw4 W)
            (nodeBaseInv_gSplitAdj W hE))))
  have hLoop := (recordsAre_fin_loop
    (fun τ : Fin S =>
      timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ)))
    (fun k => nodeRemPend W slotQ k * (prefixProd (nodeStepSlot hl W P) k * E2))
    (fun τ => timeSlotG_elem W.timeSlotDisj
      (elem_colourStepG (prepLG_spec W.colWires _) (colQG_spec W.colWires _)
        (chMdG_spec W.colWires) (fun d => (hCall τ d).elem)))
    (fun τ => nodeAssemble_loop_step W P slotQ hCall E2 hE2_base τ)).2.1
  have hE0_eq : nodeRemPend W slotQ 0 * (prefixProd (nodeStepSlot hl W P) 0 * E2) =
      pendAll W.labAdj W.resFlat
        (fun x τ k => slotQ (Fin.init x) (if x (Fin.last (Lr + Lc + Lin)) then τ.rev else τ)
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) * E2 := by
    simp only [nodeRemPend, List.drop_zero, prefixProd, Matrix.one_mul]
    rw [← pendAll_split_slots W slotQ]
  have hES_eq : nodeRemPend W slotQ (2 ^ Round.hcL l h) *
        (prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) * E2) =
      prefixProd (nodeStepSlot hl W P) (2 ^ Round.hcL l h) * E2 := by
    have hdropS : (List.finRange (2 ^ Round.hcL l h)).drop (2 ^ Round.hcL l h) = [] := by
      rw [List.drop_eq_nil_iff]; simp
    simp only [nodeRemPend, hdropS, List.map_nil, List.prod_nil, Matrix.one_mul]
  rw [hE0_eq, show nodeRemPend W slotQ S * (prefixProd (nodeStepSlot hl W P) S * E2) =
        prefixProd (nodeStepSlot hl W P) S * E2 from hES_eq,
      show S * (3 * mCall) = 3 * S * mCall by ring] at hLoop
  unfold nodeAssemble
  have h1 := RecordsAre.ofList_seq (gs :=
      gSplitAdj W.gIn W.adj W.gAdj ++
      revSwapPend W.adj W.resFlat ++
      Circ.hReg W.sel ++
      selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2) ++
      preWalshGates CSF hl hh W P ++
      preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1))
    (hLoop.congr_in (nodeAssemble_preList_eval W P slotQ E hE).symm)
  have h2 := Parity.RecordsAre.seq_ofList (gs :=
      postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1) ++
      postWalshGates CSF hl hh W P ++
      Circ.hReg W.sel ++
      (gSplitAdj W.gIn W.adj W.gAdj).reverse) h1
  refine h2.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one]
  simp only [Circ.listOp_append, Matrix.mul_assoc]
  have hS_base := nodeAssemble_done_base W P hE2_base S
  rw [listOp_postGradeG_mul W.gradeWires (fun z c hz =>
      ⟨(hS_base z c hz).gradeAnc 0, (hS_base z c hz).gradeAnc 1⟩),
    show W.grade = W.nw Prog.gN from rfl, postGradeOp_eq_blk_nw W.nw_injective]
  change _ * (_ * (_ * (nodePostGOp W * (prefixProd (nodeStepSlot hl W P) S * E2)))) = _
  have hPG_base : ∀ z c, (nodePostGOp W * (prefixProd (nodeStepSlot hl W P) S * E2)) z c ≠ 0 →
      NodeBaseInv W z :=
    supp_blk_mul (fun _ _ => nodeBaseInv_of_agreeOff_nw W) hS_base
  rw [listOp_postWalshGates_mul W P _ hPG_base, show W.sel = (fun s => W.nw4 (.inl s)) from rfl,
    listOp_hReg_sel_eq_blk_nw4 W.nw4_injective]
  change Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj).reverse *
      (nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W * (prefixProd (nodeStepSlot hl W P) S * E2)))) = _
  have hrw : nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W * (prefixProd (nodeStepSlot hl W P) S * E2))) =
      Colour.blk W.targ (fun z =>
        execOp (Round.decU hl (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
          (z W.adj) (z W.en)) * E1 := by
    have ha : nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W * (prefixProd (nodeStepSlot hl W P) S * E2))) =
        (nodeHSelOp W * (nodePostWOp W P * (nodePostGOp W *
          (prefixProd (nodeStepSlot hl W P) S *
            (nodePreGOp W * (nodePreWOp W P * (nodeSsfOp W * nodeHSelOp W))))))) * E1 := by
      simp only [E2, Matrix.mul_assoc]
    rw [ha, nodeAssemble_full_op W P]
  have hcomm_rev_targ :
      Commute (Circ.listOp (gSplitAdj W.gIn W.adj W.gAdj).reverse)
        (Colour.blk W.targ (fun z =>
          execOp (Round.decU hl (h + 1) (P (z ∘ W.labR) (z ∘ W.labC) (z ∘ W.labIn)))
            (z W.adj) (z W.en))) := by
    refine comm_classical_blk (Circ.classical_reverse (gSplitAdj_classical _ _ _))
      (((gSplitAdj_frame W.gIn W.adj W.gAdj).reverse).mono fun v hv a ha => by
        rcases hv with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> exact W.ne_of (by simp) ha)
      (fun z => ?_)
    have hnt : ∀ v, (∀ q, W.gAdj q ≠ v) →
        Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z v = z v := fun v hv =>
      listFn_of_notTarget (notTarget_reverse (gSplitAdj_notTarget W.gIn W.adj W.gAdj hv)) z
    have hR : Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labR = z ∘ W.labR :=
      funext fun i => hnt _ (fun _ => W.ne_of (by simp))
    have hC : Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labC = z ∘ W.labC :=
      funext fun j => hnt _ (fun _ => W.ne_of (by simp))
    have hIn : Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z ∘ W.labIn = z ∘ W.labIn :=
      funext fun k => hnt _ (fun _ => W.ne_of (by simp))
    have hadj : Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z W.adj = z W.adj :=
      hnt _ (fun _ => W.ne_of (by simp))
    have hen : Circ.listFn (gSplitAdj W.gIn W.adj W.gAdj).reverse z W.en = z W.en :=
      hnt _ (fun _ => W.ne_of (by simp))
    simp only [hR, hC, hIn, hadj, hen]
  rw [hrw, ← Matrix.mul_assoc, hcomm_rev_targ.eq, Matrix.mul_assoc]
  simp only [E1, ← Matrix.mul_assoc (Circ.listOp (gSplitAdj _ _ _).reverse),
    listOp_gSplitAdj_rev_mul, Matrix.one_mul]

/-! ### Resource count bounds `counts_nodeAssemble` -/

lemma tofCount_nodeAssemble_le (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι} {T_c : ℕ}
    (hT : ∀ τ d, (cCall τ d).tofCount ≤ T_c) :
    (nodeAssemble CSF hl hh W P cCall).tofCount ≤
      3 * 2 ^ Round.hcL l h * T_c +
      2 ^ Round.hcL l h * (50 * Round.hcL l h + 6 * Round.jcL l h +
        16 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 350) +
      6 * 2 ^ Round.hcL l h * Kper * wP +
      2 * CSF.C_seed * (l + 1) ^ 4 + 28 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      4 * ((CSF.fam l).r h + 2) * 2 ^ Lc := by
  have hH0 : ((Circ.hReg W.sel).map Gate.tof).sum = 0 := by
    apply List.sum_eq_zero; intro x hx
    simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; rfl
  have hPreW : ((preWalshGates CSF hl hh W P).map Gate.tof).sum ≤
      2 * ((CSF.fam l).r h + 2) * 2 ^ Lc + CSF.C_seed * (l + 1) ^ 4 := by
    unfold preWalshGates preWalshLoad
    refine (tof_walshWordWrap_le CSF hl hh _ _ false _).trans ?_
    have h1 := tof_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (preSeedTable P)
    have h2 : 2 * (2 ^ Lc * (CSF.fam l).r h + 2 * 2 ^ Lc) =
        2 * ((CSF.fam l).r h + 2) * 2 ^ Lc := by ring
    omega
  have hPostW : ((postWalshGates CSF hl hh W P).map Gate.tof).sum ≤
      2 * ((CSF.fam l).r h + 2) * 2 ^ Lc + CSF.C_seed * (l + 1) ^ 4 := by
    unfold postWalshGates postWalshLoad
    refine (tof_walshWordWrap_le CSF hl hh _ _ true _).trans ?_
    have h1 := tof_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed (postSeedTable P)
    have h2 : 2 * (2 ^ Lc * (CSF.fam l).r h + 2 * 2 ^ Lc) =
        2 * ((CSF.fam l).r h + 2) * 2 ^ Lc := by ring
    omega
  have hRev : ((revSwapPend W.adj W.resFlat).map Gate.tof).sum ≤
      6 * 2 ^ Round.hcL l h * Kper * wP := by
    refine (tof_revSwapPend_le W.adj W.resFlat).trans ?_
    have : 2 ^ Round.hcL l h * (3 * Kper) * (wP + wP) = 6 * 2 ^ Round.hcL l h * Kper * wP := by ring
    omega
  have hSlot : ∀ τ : Fin (2 ^ Round.hcL l h),
      (timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ))).tofCount ≤
      3 * T_c + (50 * Round.hcL l h + 6 * Round.jcL l h +
        16 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 350) := by
    intro τ
    rw [tofCount_timeSlotG]
    have hcol := tofCount_colourStepG_le (W := W.colWires)
      (colPrepW W.colWires (colAtSlot l h τ))
      (colTestW W.colWires (colAtSlot l h τ))
      (colChMdW W.colWires) (cCall τ)
    have hsum : (∑ d : Fin 3, (cCall τ d).tofCount) ≤ 3 * T_c := by
      simp only [Fin.sum_univ_three]
      have := hT τ 0; have := hT τ 1; have := hT τ 2; omega
    have hp : ((colPrepW W.colWires (colAtSlot l h τ)).map Gate.tof).sum ≤
        Round.hcL l h + Round.jcL l h :=
      tof_prepLG_le (colAtSlot l h τ) W.colWires.adj (W.colWires.qX Prog.gW)
        (W.colWires.qX ∘ Prog.pG) (W.colWires.qX ∘ Prog.rG)
        (fun k => W.colWires.qX (Prog.pW (.inr k))) (W.colWires.qX ∘ Prog.rI)
    have hq : ((colTestW W.colWires (colAtSlot l h τ)).map Gate.tof).sum ≤
        6 * Round.hcL l h + 8 :=
      tof_colQG_le (colAtSlot l h τ) W.colWires.adj (W.colWires.brOut 0)
        (W.colWires.p ∘ Sum.inl) (W.colWires.r ∘ Sum.inl) W.colWires.colOut W.colWires.colAnc
    have hm : ((colChMdW W.colWires).map Gate.tof).sum = 0 := tof_chMdG _ _ _ _
    omega
  have hLoop : (circSeqFin fun τ : Fin (2 ^ Round.hcL l h) =>
      timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ))).tofCount ≤
      3 * 2 ^ Round.hcL l h * T_c +
      2 ^ Round.hcL l h * (50 * Round.hcL l h + 6 * Round.jcL l h +
        16 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 350) := by
    rw [circSeqFin_tofCount]
    calc ∑ τ : Fin (2 ^ Round.hcL l h), _
        ≤ ∑ _τ : Fin (2 ^ Round.hcL l h),
            (3 * T_c + (50 * Round.hcL l h + 6 * Round.jcL l h +
              16 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
                (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 350)) :=
          Finset.sum_le_sum fun τ _ => hSlot τ
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  unfold nodeAssemble
  simp only [Circ.tofCount_seq, Circ.tofCount_ofList, List.map_append, List.sum_append,
    tof_reverse, hH0, tof_gSplitAdj]
  have hSsf := tof_selSignFlagG_le W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)
  have hPreG := tof_preGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  have hPostG := tof_postGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  have h2e : 2 * CSF.C_seed * (l + 1) ^ 4 =
      CSF.C_seed * (l + 1) ^ 4 + CSF.C_seed * (l + 1) ^ 4 := by ring
  have h4r : 4 * ((CSF.fam l).r h + 2) * 2 ^ Lc =
      2 * ((CSF.fam l).r h + 2) * 2 ^ Lc + 2 * ((CSF.fam l).r h + 2) * 2 ^ Lc := by ring
  have h2g : 2 * (2 ^ Lr * 2 ^ Lin) = 2 ^ Lr * 2 ^ Lin + 2 ^ Lr * 2 ^ Lin := by ring
  omega

lemma opCount_nodeAssemble_le (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι} {G_c : ℝ}
    (hG : ∀ τ d, ((cCall τ d).opCount : ℝ) ≤ G_c) :
    ((nodeAssemble CSF hl hh W P cCall).opCount : ℝ) ≤
      3 * (2 ^ Round.hcL l h : ℝ) * G_c +
      (2 ^ Round.hcL l h : ℝ) * (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
        48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519) +
      18 * (2 ^ Round.hcL l h : ℝ) * (Kper : ℝ) * (wP : ℝ) +
      2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 +
      6 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) +
      120 * (2 * ((CSF.fam l).r h + 2 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * (4 * ((CSF.fam l).r h : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
  have hWalshLen : ∀ (isPost : Bool) (tb : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin (Lin + 1)) →
      Bits (Fin ((CSF.fam l).r h))),
      ((walshWordWrap CSF hl hh W.walshPhi W.en isPost
        (extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb)).length : ℝ) ≤
        (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 2 +
        120 * (((CSF.fam l).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
        96 * (2 * ((CSF.fam l).r h : ℝ)) *
          (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by
    intro isPost tb
    have h1 : ((walshWordWrap CSF hl hh W.walshPhi W.en isPost
        (extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb)).length : ℝ) ≤
        2 * ((extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb).length : ℝ) +
          (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 2 := by
      have hn := length_walshWordWrap_le CSF hl hh W.walshPhi W.en isPost
        (extRead W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb)
      exact_mod_cast hn
    have h2 := length_extRead_le W.gAdj W.labC W.wEc W.wWork W.wAcc W.wSeed tb
    have hpow : (2 : ℝ) ^ (Lin + 1) = 2 * (2 : ℝ) ^ Lin := by rw [pow_succ]; ring
    rw [hpow] at h2
    have hc_pos : (0 : ℝ) ≤ (2 : ℝ) ^ Lc := by positivity
    have hr_nn : (0 : ℝ) ≤ ((CSF.fam l).r h : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hPreW : ((preWalshGates CSF hl hh W P).length : ℝ) ≤
      (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 2 +
      120 * (((CSF.fam l).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
      96 * (2 * ((CSF.fam l).r h : ℝ)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    hWalshLen false (preSeedTable P)
  have hPostW : ((postWalshGates CSF hl hh W P).length : ℝ) ≤
      (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 2 +
      120 * (((CSF.fam l).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
      96 * (2 * ((CSF.fam l).r h : ℝ)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
    hWalshLen true (postSeedTable P)
  have hH : ((Circ.hReg W.sel).length : ℝ) = 4 := by
    have : (Circ.hReg W.sel).length = 4 := by simp [Circ.hReg, Circ.hLayer]
    exact_mod_cast this
  have hRev : ((revSwapPend W.adj W.resFlat).length : ℝ) ≤
      18 * (2 ^ Round.hcL l h : ℝ) * (Kper : ℝ) * (wP : ℝ) := by
    have hn := length_revSwapPend_le W.adj W.resFlat
    have hcast : ((3 * 2 ^ Round.hcL l h * (3 * Kper) * (wP + wP) : ℕ) : ℝ) =
        18 * (2 ^ Round.hcL l h : ℝ) * (Kper : ℝ) * (wP : ℝ) := by push_cast; ring
    have hr : ((revSwapPend W.adj W.resFlat).length : ℝ) ≤
        ((3 * 2 ^ Round.hcL l h * (3 * Kper) * (wP + wP) : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hGS : ((gSplitAdj W.gIn W.adj W.gAdj).length : ℝ) = 3 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) := by
    rw [length_gSplitAdj]; push_cast; ring
  have hSsf : ((selSignFlagG W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)).length : ℝ) ≤
      36 := by exact_mod_cast length_selSignFlagG_le W.en W.sel W.flag4 (W.selAnc 0) (W.selAnc 1) (W.selAnc 2)
  have hPreG : ((preGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)).length : ℝ) ≤ 20 := by
    exact_mod_cast length_preGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  have hPostG : ((postGradeG W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)).length : ℝ) ≤ 20 := by
    exact_mod_cast length_postGradeG_le W.adj W.en W.grade (W.gradeAnc 0) (W.gradeAnc 1)
  have hSlot : ∀ τ : Fin (2 ^ Round.hcL l h),
      ((timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ))).opCount : ℝ) ≤
      3 * G_c + (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
        48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519) := by
    intro τ
    have hts := opCount_timeSlotG_le W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
      (colourStepG W.colWires (colPrepW W.colWires (colAtSlot l h τ))
        (colTestW W.colWires (colAtSlot l h τ)) (colChMdW W.colWires) (cCall τ))
    have hcol := opCount_colourStepG_le (W := W.colWires)
      (colPrepW W.colWires (colAtSlot l h τ))
      (colTestW W.colWires (colAtSlot l h τ))
      (colChMdW W.colWires) (cCall τ)
    have hp : (colPrepW W.colWires (colAtSlot l h τ)).length ≤
        6 * Round.hcL l h + 4 * Round.jcL l h :=
      length_prepLG_le (colAtSlot l h τ) W.colWires.adj (W.colWires.qX Prog.gW)
        (W.colWires.qX ∘ Prog.pG) (W.colWires.qX ∘ Prog.rG)
        (fun k => W.colWires.qX (Prog.pW (.inr k))) (W.colWires.qX ∘ Prog.rI)
    have hq : (colTestW W.colWires (colAtSlot l h τ)).length ≤
        36 * Round.hcL l h + 40 :=
      length_colQG_le (colAtSlot l h τ) W.colWires.adj (W.colWires.brOut 0)
        (W.colWires.p ∘ Sum.inl) (W.colWires.r ∘ Sum.inl) W.colWires.colOut W.colWires.colAnc
    have hm : (colChMdW W.colWires).length = 3 := length_chMdG _ _ _ _
    have hcomb : (timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ)) (colChMdW W.colWires) (cCall τ))).opCount ≤
        (∑ d : Fin 3, (cCall τ d).opCount) +
          (272 * Round.hcL l h + 24 * Round.jcL l h +
            48 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 1519) := by
      omega
    have hcombR : ((timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ)) (colChMdW W.colWires) (cCall τ))).opCount : ℝ) ≤
        ((cCall τ 0).opCount : ℝ) + ((cCall τ 1).opCount : ℝ) + ((cCall τ 2).opCount : ℝ) +
          (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
            48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
              (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519) := by
      have hr : ((timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
          (colourStepG W.colWires (colPrepW W.colWires (colAtSlot l h τ))
            (colTestW W.colWires (colAtSlot l h τ)) (colChMdW W.colWires) (cCall τ))).opCount : ℝ) ≤
          (((∑ d : Fin 3, (cCall τ d).opCount) +
            (272 * Round.hcL l h + 24 * Round.jcL l h +
              48 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
                (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 1519) : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      simp only [Fin.sum_univ_three, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hr
      linarith
    have h0 := hG τ 0; have h1 := hG τ 1; have h2 := hG τ 2
    linarith
  have hLoop : ((circSeqFin fun τ : Fin (2 ^ Round.hcL l h) =>
      timeSlotG W.adj W.en W.tsE (colAtSlot l h τ) W.ts W.sig W.tsAnc
        (colourStepG W.colWires
          (colPrepW W.colWires (colAtSlot l h τ))
          (colTestW W.colWires (colAtSlot l h τ))
          (colChMdW W.colWires)
          (cCall τ))).opCount : ℝ) ≤
      3 * (2 ^ Round.hcL l h : ℝ) * G_c +
      (2 ^ Round.hcL l h : ℝ) * (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
        48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519) := by
    rw [circSeqFin_opCount, Nat.cast_sum]
    calc ∑ τ : Fin (2 ^ Round.hcL l h), _
        ≤ ∑ _τ : Fin (2 ^ Round.hcL l h),
            (3 * G_c + (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
              48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
                (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519)) :=
          Finset.sum_le_sum fun τ _ => hSlot τ
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  unfold nodeAssemble
  simp only [Circ.opCount_seq, Circ.opCount_ofList, List.length_append, List.length_reverse,
    Nat.cast_add, Nat.cast_ofNat]
  have hC1 : 120 * (2 * (((CSF.fam l).r h : ℝ) + 2)) * (2 : ℝ) ^ Lc =
      120 * (((CSF.fam l).r h : ℝ) + 2) * (2 : ℝ) ^ Lc +
      120 * (((CSF.fam l).r h : ℝ) + 2) * (2 : ℝ) ^ Lc := by ring
  have hC2 : 96 * (4 * ((CSF.fam l).r h : ℝ)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) =
      96 * (2 * ((CSF.fam l).r h : ℝ)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) +
      96 * (2 * ((CSF.fam l).r h : ℝ)) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) := by ring
  rw [hC1, hC2]
  linarith

/-- **Bundled elementary status and resource count bounds for `nodeAssemble`**. -/
theorem counts_nodeAssemble (W : NodeWires CSF hl hh Lr Lc Lin Kper wP scrCall ι)
    (P : Bits (Fin Lr) → Bits (Fin Lc) → Bits (Fin Lin) → Round.FDesc (CSF.fam l) (h + 1))
    {cCall : Fin (2 ^ Round.hcL l h) → Fin 3 → Circ ι}
    {T_c : ℕ} {G_c : ℝ}
    (hElem : ∀ τ d, (cCall τ d).Elem)
    (hT : ∀ τ d, (cCall τ d).tofCount ≤ T_c)
    (hG : ∀ τ d, ((cCall τ d).opCount : ℝ) ≤ G_c) :
    (nodeAssemble CSF hl hh W P cCall).Elem ∧
    nodeScrN CSF hl hh Lr Lc Lin scrCall ≤
      scrCall +
      2 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
        (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) +
      4 * Round.hcL l h + 2 * CSF.C_seed * (l + 1) ^ 4 + 55 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      ((CSF.fam l).r h + 2) * 2 ^ Lc ∧
    (nodeAssemble CSF hl hh W P cCall).tofCount ≤
      3 * 2 ^ Round.hcL l h * T_c +
      2 ^ Round.hcL l h * (50 * Round.hcL l h + 6 * Round.jcL l h +
        16 * Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) + 350) +
      6 * 2 ^ Round.hcL l h * Kper * wP +
      2 * CSF.C_seed * (l + 1) ^ 4 + 28 +
      2 * (2 ^ Lr * 2 ^ Lin) +
      4 * ((CSF.fam l).r h + 2) * 2 ^ Lc ∧
    ((nodeAssemble CSF hl hh W P cCall).opCount : ℝ) ≤
      3 * (2 ^ Round.hcL l h : ℝ) * G_c +
      (2 ^ Round.hcL l h : ℝ) * (272 * (Round.hcL l h : ℝ) + 24 * (Round.jcL l h : ℝ) +
        48 * (Fintype.card (Prog.WN (Round.hcL l h) (Round.jcL l h)
          (Round.WW4 (Round.gridExp l) (Round.hcL l) (Round.jcL l) h)) : ℝ) + 1519) +
      18 * (2 ^ Round.hcL l h : ℝ) * (Kper : ℝ) * (wP : ℝ) +
      2 * (CSF.C_seed : ℝ) * ((l : ℝ) + 1) ^ 4 + 88 +
      6 * ((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lin) +
      120 * (2 * ((CSF.fam l).r h + 2 : ℕ) : ℝ) * (2 : ℝ) ^ Lc +
      96 * (4 * ((CSF.fam l).r h : ℕ) : ℝ) *
        (((2 : ℝ) ^ Lr * (2 : ℝ) ^ Lc) / Real.logb 2 (2 + (2 : ℝ) ^ Lc) * (2 : ℝ) ^ Lin) :=
  ⟨nodeAssemble_elem W P hElem, nodeScrN_le CSF hl hh Lr Lc Lin scrCall,
   tofCount_nodeAssemble_le W P hT, opCount_nodeAssemble_le W P hG⟩

end AssemblyDefs

end NodeAssemble

end Prop21

end Graded
