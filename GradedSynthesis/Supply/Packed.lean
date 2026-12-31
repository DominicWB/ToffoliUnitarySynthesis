import GradedSynthesis.Phys.CallBank
import GradedSynthesis.Supply.Feed
import GradedSynthesis.Phys.CallPhase
import GradedSynthesis.Phys.CallSize

/-!
# The supply consuming one packed parent (Section 6.3 with the bank of Lemma 6.2)

The parent supplies one pending phase state of the dense bank matrix `F̂_x` (`Bank.BatchW.Fhat`) on
a register of `2Rq` qubits. The matrix depends on the preserved outer label `x` alone and contains
every group; the group is chosen afterwards by one-hot group indicators that select the routing.

* `Bank.BatchW.bank_feed_records`: **one packed consumption.** The mapped bank preparation
  `pre`, the consumption of the pending state on the two banks (`Circ.feedWith`, with the
  correction selected by `x` and the observed record) and the reversed preparation imprint the
  selected template phase `selPhase` of the group on the event ports, with the exact record list
  `teleWeights (R q)`, every routing wire restored and the parent register reset
  (`Bank.BatchW.bank_feed_reset`).
* `Supply.Wires.records_states_packed`: **the supply with the packed parent.** For `H` triples the
  `h = (q² + 2q) H` events are the stored matrices `Parity.encVal` of every triple, with ports on
  the two halves of the stored registers. The supply's label is the outer label followed by the
  group indicators, and its data is the data of the indicated group (`Supply.grpData`). The supply
  with the packed consumption as its joint phase applies the destination phase of the selected
  group, with the records `teleWeights (R q_t)` of the single packed consumption,
  `q_t` the tile width.
* `Bank.oneTile`: one tile of size `w` per event of width `w > 0`.
* `Supply.Wires.counts_packedFeed`, `Supply.Wires.counts_states_packed`: Toffoli and operation
  counts of the packed consumption and of the supply with it, both directions of the bank
  preparation included, with the reads of the routing settings (`2 M N_a`) and of the correction
  as separate terms; the elementary circuit.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Bank.BatchW

open Parity

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K : ℕ}

/-- **One packed consumption.** On inputs with a clean parent register, the correction condition
`P` and good bank scratch with one-hot group indicators, the mapped preparation, the consumption
of the parent's pending state on the two banks and the reversed preparation apply the selected
template phase, with the records `teleWeights (R q)`. -/
theorem bank_feed_records {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (hm : IsBank m)
    (rt : Router R h) (hrt : Tests m rt) (hq : 0 < q)
    {f : BatchW H w M R q h K (ancN rt.k R) → ι} (hf : Function.Injective f)
    {L : ℕ} {r : Fin (R * q + R * q) → ι} {lab : Fin L → ι}
    (hfr : ∀ x i, f x ≠ r i) (hfl : ∀ x i, f x ≠ lab i)
    (hW : FeedWires r (bankReg f) lab)
    (G : Bits (Fin L) → Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))
    {corr : Bits (Fin (R * q + R * q)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr lab (bankReg f) (fun u => blockQ (Fhat τ m (G u))) P)
    (hP : Indep (fun v => ∃ x, f x = v) P)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {Y : Matrix (Bits ι) Kc ℂ}
    (hY : ∀ z k, Y z k ≠ 0 → (z ∘ r = bzero ∧ P z) ∧ Good (z ∘ f)) :
    RecordsAre
      ((Circ.ofList ((pre τ m rt).map (Gate.map f))).seq
        ((Circ.feedWith r (bankReg f) corr).seq
          (Circ.ofList ((pre τ m rt).reverse.map (Gate.map f)))))
      (selQ lab r (fun u => blockQ (Fhat τ m (G u))) * Circ.listOp (Circ.hReg r) * Y)
      (mono id (fun z => sgn (selPhase (G (z ∘ lab)) (z ∘ f))) * Y)
      1 (teleWeights (R * q)) := by
  set Q : Bits (Fin L) → Matrix (Fin (R * q + R * q)) (Fin (R * q + R * q)) (ZMod 2) :=
    fun u => blockQ (Fhat τ m (G u)) with hQ
  set gs := (pre τ m rt).map (Gate.map f) with hgs
  have hFr : Circ.Frame gs (fun v => ∃ x, f x = v) := Circ.frame_map_range f _
  have hθ : Indep (fun v => ∃ x, f x = v)
      (fun z : Bits ι => sgn (zquad (Q (z ∘ lab)) (z ∘ r))) := by
    intro z z' hzz
    have e1 : z ∘ lab = z' ∘ lab :=
      funext fun i => hzz (lab i) (by rintro ⟨x, hx⟩; exact hfl x i hx)
    have e2 : z ∘ r = z' ∘ r :=
      funext fun i => hzz (r i) (by rintro ⟨x, hx⟩; exact hfr x i hx)
    simp only [e1, e2]
  have hc1 : Circ.listOp gs * selQ lab r Q = selQ lab r Q * Circ.listOp gs :=
    (mono_id_comm_listOp hFr hθ).symm
  have hc2 : Circ.listOp gs * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * Circ.listOp gs := by
    apply listOp_comm_of_disjoint hFr (frame_hReg r)
    rintro v ⟨x, rfl⟩ ⟨i, hi⟩
    exact hfr x i hi.symm
  have hin : selQ lab r Q * Circ.listOp (Circ.hReg r) * (Circ.listOp gs * Y) =
      Circ.listOp gs * (selQ lab r Q * Circ.listOp (Circ.hReg r) * Y) := by
    rw [← Matrix.mul_assoc (Circ.listOp gs), ← Matrix.mul_assoc (Circ.listOp gs), hc1,
      Matrix.mul_assoc (selQ lab r Q) (Circ.listOp gs), hc2]
    simp only [Matrix.mul_assoc]
  have hInd : Indep (fun v => ∃ x, f x = v) (fun z : Bits ι => z ∘ r = bzero ∧ P z) := by
    intro z z' hzz
    have e1 : z ∘ r = z' ∘ r :=
      funext fun i => hzz (r i) (by rintro ⟨x, hx⟩; exact hfr x i hx)
    simp only [e1, hP z z' hzz]
  have hY' : ∀ z k, (Circ.listOp gs * Y) z k ≠ 0 → z ∘ r = bzero ∧ P z :=
    supp_listOp_mul hFr hInd (fun z k hz => (hY z k hz).1)
  have hmid := RecordsAre.feedWith hW Q hc hY'
  have hpost := RecordsAre.seq_ofList (gs := (pre τ m rt).reverse.map (Gate.map f)) hmid
  have hall := RecordsAre.ofList_seq (gs := gs) (hpost.congr_in hin)
  have hsel : selQ lab (bankReg f) Q =
      mono id (fun z => sgn (Circ.zbil (Fhat τ m (G (z ∘ lab)))
        (z ∘ f ∘ bankL) (z ∘ f ∘ bankR))) := by
    unfold selQ
    congr 1
    funext z
    rw [hQ]
    dsimp only
    rw [zquad_blockQ, bankReg_castAdd, bankReg_natAdd]
  have hFz : ∀ (z : Bits ι) (u : Bits (BatchW H w M R q h K (ancN rt.k R))),
      (fun z : Bits ι => G (z ∘ lab)) (Function.extend f u z) = G (z ∘ lab) := by
    intro z u
    dsimp only
    congr 1
    funext i
    exact Function.extend_apply' _ _ _ (by rintro ⟨x, hx⟩; exact hfl x i hx)
  refine hall.congr_out ?_
  rw [Matrix.mul_one, Matrix.mul_one, hsel, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact bank_event_dep τ m rt hf hq hm hrt (fun z => G (z ∘ lab)) hFz Y
    (fun z k hz => (hY z k hz).2)

/-- **The parent register is reset** by the packed consumption: its output is supported on
`r = 0` (and keeps the bank scratch clean). -/
theorem bank_feed_reset {ι : Type*} [Fintype ι] [DecidableEq ι] {θ : Bits ι → ℂ} {r : Fin R → ι}
    {Kc : Type*} {Y : Matrix (Bits ι) Kc ℂ} (hY : ∀ z k, Y z k ≠ 0 → z ∘ r = bzero) :
    ∀ z k, (mono id θ * Y) z k ≠ 0 → z ∘ r = bzero :=
  supp_mono_id_mul hY

/-- The gates of the bank preparation are classical, hence free of `T` gates. -/
lemma pre_noT (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h) :
    ∀ g ∈ pre (K := K) τ m rt, g.NoT := by
  intro g hg
  simp only [pre, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩
  · exact Circ.Classical.noT (Circ.xorInto_classical _ _ g hg)
  · exact (Circ.Classical.noT (rt.route_classical g' hg')).map _
  · exact (Circ.Classical.noT (rt.route_classical g' hg')).map _

/-- The Toffoli gates of the bank preparation are those of its two scatters. -/
lemma tof_pre_le (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
    (rt : Router R h) :
    ((pre (K := K) τ m rt).map Gate.tof).sum ≤ 2 * (q * (2 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
  rw [← cost_pre τ m rt]
  exact List.sum_le_sum fun g _ => g.tof_le_cost

end Bank.BatchW

/-! ### One tile per event -/

namespace Bank

lemma nblk_self {w : ℕ} (hw : 0 < w) : nblk w w = 1 := by
  unfold nblk
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- **One tile per event**: with tile size `w` and every event of width `w > 0`, the tiles are the
events. -/
noncomputable def oneTile (H w : ℕ) (hw : 0 < w) : Fin H ≃ TileIdx (fun _ : Fin H => w) w :=
  Equiv.ofBijective (fun e => ⟨e, (⟨0, by rw [nblk_self hw]; omega⟩,
      ⟨0, by rw [nblk_self hw]; omega⟩)⟩) (by
    constructor
    · intro e e' h
      simp only [Sigma.mk.inj_iff] at h
      exact h.1
    · rintro ⟨e, i, j⟩
      refine ⟨e, ?_⟩
      have hn : nblk ((fun _ : Fin H => w) e) w = 1 := nblk_self hw
      have hi : (i : ℕ) = 0 := by have := i.isLt; omega
      have hj : (j : ℕ) = 0 := by have := j.isLt; omega
      show (⟨e, (⟨0, _⟩, ⟨0, _⟩)⟩ : TileIdx (fun _ : Fin H => w) w) = ⟨e, (i, j)⟩
      congr 1
      exact Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))

end Bank

/-! ### The supply with the packed parent -/

namespace Supply

open Parity Bank

section Data

variable {Lx M q H w : ℕ}

/-- **The data of the supply with group indicators in its label**: the label is the outer label
followed by `M` group indicators, and the data is that of the indicated group. -/
def grpData (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2)) :
    Data (Lx + M) q H w :=
  fun lbl p c => ∑ a, bv (lbl (Fin.natAdd Lx a)) • G (fun i => lbl (Fin.castAdd M i)) a p c

/-- **The bank data**: event `e` of group `a` is the stored matrix `evE e` of that group. -/
def bankData {H' : ℕ} (evE : Fin H' ≃ Fin H × Enc q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (x : Bits (Fin Lx)) :
    Fin M → (e : Fin H') →
      Matrix (Fin ((fun _ : Fin H' => w) e)) (Fin ((fun _ : Fin H' => w) e)) (ZMod 2) :=
  fun a e => encVal (fun p => G x a p (evE e).1) (evE e).2

lemma encVal_sum_smul {α : Type*} [Fintype α] (c : α → ZMod 2)
    (g : α → Fin q × Fin q → Matrix (Fin w) (Fin w) (ZMod 2)) (k : Enc q) :
    encVal (fun p => ∑ a, c a • g a p) k = ∑ a, c a • encVal (g a) k := by
  rcases k with p | i | j
  · rfl
  · simp only [encVal, Finset.smul_sum]
    exact Finset.sum_comm
  · simp only [encVal, Finset.smul_sum]
    exact Finset.sum_comm

lemma zbil_sum_smul {α : Type*} [Fintype α] {n : ℕ} (c : α → ZMod 2)
    (A : α → Matrix (Fin n) (Fin n) (ZMod 2)) (x y : Bits (Fin n)) :
    Circ.zbil (∑ a, c a • A a) x y = ∑ a, c a * Circ.zbil (A a) x y := by
  unfold Circ.zbil
  calc ∑ i, ∑ j, (∑ a, c a • A a) i j * bv (x i) * bv (y j)
      = ∑ i, ∑ j, ∑ a, c a * (A a i j * bv (x i) * bv (y j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.sum_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        ring
    _ = ∑ i, ∑ a, ∑ j, c a * (A a i j * bv (x i) * bv (y j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, c a * (A a i j * bv (x i) * bv (y j)) := Finset.sum_comm
    _ = ∑ a, c a * ∑ i, ∑ j, A a i j * bv (x i) * bv (y j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

lemma sum_comm3 {α β γ N : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid N]
    (f : α → β → γ → N) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- The packed consumption: mapped preparation, consumption of the pending state on the banks,
reversed preparation. -/
noncomputable def packedFeed {ι : Type*} [Fintype ι] [DecidableEq ι] {H' Rb qt hb Kb : ℕ}
    (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (rt : Router Rb hb)
    (f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι) (corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι)) :
    Circ ι :=
  (Circ.ofList ((BatchW.pre τ m rt).map (Gate.map f))).seq
    ((Circ.feedWith r (BatchW.bankReg f) corr).seq
      (Circ.ofList ((BatchW.pre τ m rt).reverse.map (Gate.map f))))

end Data

namespace Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w : ℕ}
variable (W : Wires ι (Lx + M) q H w)

/-- The outer label of the supply (without the group indicators). -/
def labX (i : Fin Lx) : ι := W.lab (Fin.castAdd M i)

/-- The group indicators of the supply. -/
def indG (a : Fin M) : ι := W.lab (Fin.natAdd Lx a)

/-- **The joint phase of the group data** is the indicated sum of the joint phases of the groups,
read as bilinear forms on the two halves of the stored registers. -/
theorem jointPh_grpData
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (z : Bits ι) :
    W.jointPh (grpData G) z = ∑ a, bv (z (W.indG a)) * ∑ c, ∑ k,
      Circ.zbil (encVal (fun p => G (z ∘ W.labX) a p c) k)
        (fun i => z (W.sW c k (Fin.castAdd w i))) (fun i => z (W.sW c k (Fin.natAdd w i))) := by
  unfold jointPh
  simp only [zquad_blockQ]
  have e : ∀ c k, encVal (fun p => grpData G (z ∘ W.lab) p c) k =
      ∑ a, bv (z (W.indG a)) • encVal (fun p => G (z ∘ W.labX) a p c) k := by
    intro c k
    exact encVal_sum_smul (fun a => bv (z (W.indG a))) (fun a p => G (z ∘ W.labX) a p c) k
  simp only [e, zbil_sum_smul, Finset.mul_sum]
  exact sum_comm3 _

/-- **The selected template phase of the packed bank is the joint phase of the supply**, when the
event ports are the halves of the stored registers and the bank's group indicators are the
supply's group indicators. -/
theorem selPhase_bankData {H' Rb qt hb Kb ng : ℕ} (evE : Fin H' ≃ Fin H × Enc q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    {f : BatchW H' (fun _ => w) M Rb qt hb Kb ng → ι}
    (hA : ∀ e i, f (BatchW.portA e i) = W.sW (evE e).1 (evE e).2 (Fin.castAdd w i))
    (hB : ∀ e i, f (BatchW.portB e i) = W.sW (evE e).1 (evE e).2 (Fin.natAdd w i))
    (hind : ∀ a, f (BatchW.ind a) = W.indG a) (z : Bits ι) :
    BatchW.selPhase (bankData evE G (z ∘ W.labX)) (z ∘ f) = W.jointPh (grpData G) z := by
  rw [W.jointPh_grpData G z]
  unfold BatchW.selPhase
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, hind a]
  congr 1
  rw [← Fintype.sum_prod_type', ← evE.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold bankData
  congr 1
  · funext i
    simp only [Function.comp_apply, hA]
  · funext i
    simp only [Function.comp_apply, hB]

/-- A gate list on the supply's own registers commutes with a pending state selected by any
label outside them. -/
theorem comm_pending_lab {gs : List (Gate ι)} (hgs : Circ.Frame gs W.Own) {Lp m : ℕ}
    {lab : Fin Lp → ι} (hlab : ∀ i a, lab i ≠ W.e (Sum.inr a)) {r : Fin m → ι}
    (hr : W.Outside r) (Q : Bits (Fin Lp) → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Circ.listOp gs * (selQ lab r Q * Circ.listOp (Circ.hReg r)) =
      selQ lab r Q * Circ.listOp (Circ.hReg r) * Circ.listOp gs := by
  have h1 : Circ.listOp gs * selQ lab r Q = selQ lab r Q * Circ.listOp gs := by
    unfold selQ
    refine (mono_id_comm_listOp hgs ?_).symm
    intro z z' hzz
    have hl : z ∘ lab = z' ∘ lab := funext fun i => hzz _ fun ⟨a, ha⟩ => hlab i a ha.symm
    have hr' : z ∘ r = z' ∘ r := funext fun i => hzz _ fun ⟨a, ha⟩ => hr i a ha.symm
    simp only [hl, hr']
  have h2 : Circ.listOp gs * Circ.listOp (Circ.hReg r) =
      Circ.listOp (Circ.hReg r) * Circ.listOp gs :=
    listOp_comm_of_disjoint hgs (hReg_frame r) fun v ⟨a, ha⟩ ⟨i, hi⟩ =>
      hr i a (hi.trans ha.symm)
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

/-- **The supply with the packed parent** (Proposition 6.3: Eqs. (160), (170) and (171) with one
packed parent). The `h` events of the bank are the stored matrices of all triples, with ports on
the halves of the stored registers, and the bank's group indicators are the group indicators of
the supply's label. On inputs with clean routing work, stored registers and bank scratch, one-hot
entry and group indicators, a clean parent register and the correction condition `P`, the
Hadamards on the destination pairs and the supply with the packed consumption as its joint phase
apply the destination phase of the indicated group, with the records `teleWeights (R q_t)` of the
single packed consumption, `q_t` the tile width. -/
theorem records_states_packed {H' Rb qt hb Kb : ℕ} (evE : Fin H' ≃ Fin H × Enc q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt) (m : Fin M → Fin hb → Fin Rb × Fin Rb)
    (hm : IsBank m) (rt : Router Rb hb) (hrt : BatchW.Tests m rt) (hqt : 0 < qt)
    {f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι} (hf : Function.Injective f)
    (hA : ∀ e i, f (BatchW.portA e i) = W.sW (evE e).1 (evE e).2 (Fin.castAdd w i))
    (hB : ∀ e i, f (BatchW.portB e i) = W.sW (evE e).1 (evE e).2 (Fin.natAdd w i))
    (hind : ∀ a, f (BatchW.ind a) = W.indG a)
    (hscr : ∀ b, (∀ e i, b ≠ BatchW.portA e i) → (∀ e i, b ≠ BatchW.portB e i) → (∀ a, b ≠ BatchW.ind a) →
      ∀ x, f b ≠ W.e x)
    {r : Fin (Rb * qt + Rb * qt) → ι} (hfr : ∀ x i, f x ≠ r i) (hr : W.Outside r)
    (hW : FeedWires r (BatchW.bankReg f) W.labX)
    {corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr W.labX (BatchW.bankReg f) (fun u => blockQ (BatchW.Fhat τ m (bankData evE G u))) P)
    (hP : Indep (fun v => ∃ x, f x = v) P) (hPown : Indep W.Own P)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧ z ∘ r = bzero ∧ P z ∧
        BatchW.Good (z ∘ f)) :
    RecordsAre ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr)))
      (selQ W.labX r (fun u => blockQ (BatchW.Fhat τ m (bankData evE G u))) *
        Circ.listOp (Circ.hReg r) * E)
      (phOp (W.destPh (grpData G)) * (Circ.listOp W.hY * E)) 1 (teleWeights (Rb * qt)) := by
  set Q : Bits (Fin Lx) → Matrix (Fin (Rb * qt + Rb * qt)) (Fin (Rb * qt + Rb * qt)) (ZMod 2) :=
    fun u => blockQ (BatchW.Fhat τ m (bankData evE G u)) with hQ
  have hlabX : ∀ i a, W.labX i ≠ W.e (Sum.inr a) := fun i a h => by
    have := W.inj h
    simp at this
  have hfl : ∀ x i, f x ≠ W.labX i := by
    intro x i h
    by_cases hxA : ∃ e j, x = BatchW.portA e j
    · obtain ⟨e, j, rfl⟩ := hxA
      rw [hA] at h
      have := W.inj h
      simp at this
    by_cases hxB : ∃ e j, x = BatchW.portB e j
    · obtain ⟨e, j, rfl⟩ := hxB
      rw [hB] at h
      have := W.inj h
      simp at this
    by_cases hxI : ∃ a, x = BatchW.ind a
    · obtain ⟨a, rfl⟩ := hxI
      rw [hind] at h
      have := W.inj h
      simp only [Sum.inl.injEq] at this
      exact absurd this (by
        intro h'
        have := congrArg Fin.val h'
        simp at this
        omega)
    · push Not at hxA hxB hxI
      exact hscr x (fun e j => hxA e j) (fun e j => hxB e j) hxI _ h
  -- the input to the joint phase
  have hY : ∀ z k, (Circ.listOp W.fwd * (Circ.listOp W.hY * E)) z k ≠ 0 →
      (z ∘ r = bzero ∧ P z) ∧ BatchW.Good (z ∘ f) := by
    have hInd : Indep W.Own (fun z : Bits ι => (z ∘ r = bzero ∧ P z) ∧ BatchW.Good (z ∘ f)) := by
      intro z z' hzz
      have h1 : (z ∘ r = bzero) = (z' ∘ r = bzero) := W.indep_outside hr (fun _ h => h) z z' hzz
      have h2 : P z = P z' := hPown z z' hzz
      have h3 : BatchW.Good (z ∘ f) = BatchW.Good (z' ∘ f) := by
        apply propext
        apply BatchW.good_congr
        intro b hbA hbB
        show z (f b) = z' (f b)
        apply hzz
        rintro ⟨a, ha⟩
        by_cases hbI : ∃ a', b = BatchW.ind a'
        · obtain ⟨a', rfl⟩ := hbI
          rw [hind] at ha
          have := W.inj ha
          simp at this
        · push Not at hbI
          exact hscr b hbA hbB hbI _ ha.symm
      show ((z ∘ r = bzero ∧ P z) ∧ BatchW.Good (z ∘ f)) = ((z' ∘ r = bzero ∧ P z') ∧ BatchW.Good (z' ∘ f))
      rw [h1, h2, h3]
    have h0 : ∀ z k, E z k ≠ 0 → (z ∘ r = bzero ∧ P z) ∧ BatchW.Good (z ∘ f) :=
      fun z k hz => ⟨⟨(hE z k hz).2.1, (hE z k hz).2.2.1⟩, (hE z k hz).2.2.2⟩
    exact supp_listOp_mul W.fwd_frame hInd (supp_listOp_mul W.hY_frame hInd h0)
  have hbank := BatchW.bank_feed_records τ m hm rt hrt hqt hf hfr hfl hW (bankData evE G) hc hP hY
  have hsel : (mono id fun z => sgn (BatchW.selPhase (bankData evE G (z ∘ W.labX)) (z ∘ f))) =
      phOp (W.jointPh (grpData G)) := by
    unfold phOp
    congr 1
    funext z
    rw [W.selPhase_bankData evE G hA hB hind z]
  rw [hsel] at hbank
  refine W.records_states_change (grpData G) (fun z k hz => (hE z k hz).1) ?_
  have hin : Circ.listOp W.fwd * (Circ.listOp W.hY *
      (selQ W.labX r Q * Circ.listOp (Circ.hReg r) * E)) =
      selQ W.labX r Q * Circ.listOp (Circ.hReg r) *
        (Circ.listOp W.fwd * (Circ.listOp W.hY * E)) := by
    rw [← Matrix.mul_assoc (Circ.listOp W.hY), W.comm_pending_lab W.hY_frame hlabX hr,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp W.fwd),
      W.comm_pending_lab W.fwd_frame hlabX hr, Matrix.mul_assoc]
  rw [hin]
  exact hbank

/-! ### Counts -/

section Counts

variable {M H' Rb qt hb Kb : ℕ}

/-- **Counts of the packed consumption**, for corrections of at most `B` gates of which at most
`T` are Toffoli gates. Toffoli gates: those of the two scatters in both directions of the bank
preparation (`2 · 2 q_t(2k 2^k + 3R)`) and of the correction. Operations, as the sum of four
parts: the copies into the tile ports and the two scatters in both directions
(`2(2 h q_t + 2 q_t(2h + 6k 2^k + 3R))`); the reads of the routing settings from the group
indicators in both directions (`2 M N_a`, `N_a = ancN k R`); and the consumption of the
`2 R q_t` parent qubits (`3 · 2 R q_t`) with its correction (`B`). -/
theorem counts_packedFeed (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (rt : Router Rb hb)
    (f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι) (corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι))
    {B T : ℕ} (hB : ∀ s, (corr s).length ≤ B) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T) :
    (packedFeed τ m rt f r corr).tofCount ≤
        2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T ∧
      (packedFeed τ m rt f r corr).opCount ≤
        2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B) := by
  have hpre := BatchW.length_pre_le (K := Kb) τ m rt
  have htp := BatchW.tof_pre_le (K := Kb) τ m rt
  have hft := tofCount_feedWith_le r (BatchW.bankReg f) corr T hT
  have hfo := opCount_feedWith_le r (BatchW.bankReg f) corr B hB
  unfold packedFeed
  simp only [Circ.tofCount_seq, Circ.opCount_seq, Circ.tofCount_ofList, Circ.opCount_ofList,
    List.map_map, List.length_map, List.length_reverse, List.map_reverse, List.sum_reverse,
    Function.comp_def, Gate.tof_map]
  have he : (fun x : Gate (BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb)) =>
      x.tof) = Gate.tof := rfl
  rw [he]
  constructor <;> omega

/-- The packed consumption has no `T` gates when its corrections have none. -/
lemma noT_packedFeed (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (rt : Router Rb hb)
    (f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι) (corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι))
    (h : ∀ s, ∀ g ∈ corr s, g.NoT) : (packedFeed τ m rt f r corr).NoT := by
  unfold packedFeed
  refine (Circ.noT_ofList fun g hg => ?_).seq ((noT_feedWith _ _ _ h).seq
    (Circ.noT_ofList fun g hg => ?_))
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact (BatchW.pre_noT τ m rt g' hg').map f
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact (BatchW.pre_noT τ m rt g' (List.mem_reverse.1 hg')).map f

variable {L : ℕ} (W : Wires ι L q H w)

/-- **Counts of the supply with the packed parent**, and of its elementary circuit: the Hadamards
on the destination pairs (`6Hw`), the flags and copies with their reversal
(`2(6q² + 2wH(3q²+2q))` operations, `2 · 2wH(3q²+2q)` Toffoli gates) and the packed consumption
(`counts_packedFeed`). Legalisation keeps the records, does not add Toffoli gates and at most
triples the operations. -/
theorem counts_states_packed (τ : Fin hb ≃ TileIdx (fun _ : Fin H' => w) qt)
    (m : Fin M → Fin hb → Fin Rb × Fin Rb) (rt : Router Rb hb)
    (f : BatchW H' (fun _ => w) M Rb qt hb Kb (BatchW.ancN rt.k Rb) → ι)
    (r : Fin (Rb * qt + Rb * qt) → ι) (corr : Bits (Fin (Rb * qt + Rb * qt)) → List (Gate ι))
    {B T : ℕ} (hB : ∀ s, (corr s).length ≤ B) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T)
    (hN : ∀ s, ∀ g ∈ corr s, g.NoT) :
    ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr))).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T) ∧
      ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr))).opCount ≤
        H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B)) ∧
      (Circ.legal ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr)))).Elem ∧
      (Circ.legal ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr)))).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T) ∧
      (Circ.legal ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr)))).opCount ≤
        3 * (H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B))) := by
  obtain ⟨hpt, hpo⟩ := counts_packedFeed τ m rt f r corr hB hT
  obtain ⟨ht, ho, -⟩ := W.counts (packedFeed τ m rt f r corr)
  have hcN : (W.circ (packedFeed τ m rt f r corr)).NoT :=
    (Circ.noT_ofList fun g hg => (W.fwd_elem g hg).noT).seq
      ((noT_packedFeed τ m rt f r corr hN).seq
        (Circ.noT_ofList fun g hg => (W.fwd_elem g (List.mem_reverse.1 hg)).noT))
  have hYN : (Circ.ofList W.hY).NoT := Circ.noT_ofList fun g hg => by
    obtain ⟨v, rfl⟩ := W.hY_gates g hg; trivial
  have h1 : ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr))).tofCount ≤
      2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (qt * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T) := by
    rw [Circ.tofCount_seq, Circ.tofCount_ofList, W.tof_hY, ht]
    omega
  have h2 : ((Circ.ofList W.hY).seq (W.circ (packedFeed τ m rt f r corr))).opCount ≤
      H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (hb * qt) + 2 * (qt * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * qt + Rb * qt) + B)) := by
    rw [Circ.opCount_seq, Circ.opCount_ofList, W.length_hY, ho]
    omega
  refine ⟨h1, h2, Circ.elem_legal (hYN.seq hcN), (Circ.tofCount_legal_le _).trans h1,
    (Circ.opCount_legal_le _).trans (Nat.mul_le_mul_left 3 h2)⟩

end Counts

end Wires

end Supply

end Graded
