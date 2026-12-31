import GradedSynthesis.Supply.Packed
import GradedSynthesis.Supply.Decoded

/-!
# The supply with the packed parent on one layout (Section 6.3 with Lemma 6.2)

`Supply.Wires.records_states_packed` is stated for any placement of the bank. Here every wire is
placed on one explicit wire type `PkW`, and every wiring hypothesis is proved:

* the supply's registers come first; its label is the outer label `x` (`Lx` wires) followed by
  `M` group indicators;
* the bank (`PkB`) has the `h = (q² + 2q) H` stored matrices as events (`evE`), tile size `w` and
  one tile per event (`Bank.oneTile`). Its ports are the two halves of the stored registers and its
  group indicators are those of the supply's label; its scratch (tile ports, banks, shared routing
  ancillas) has its own wires (`plF`);
* the parent register (`plR`, `2 R w` qubits) and the correction workspace: the `2^{Lx}`
  indicators of the outer label (`plE`) and one load wire (`plT`).

The correction of the consumption is the indicator-loaded correction `Circ.feedCorr` for the dense
bank matrix of the outer label (`packedQ`).

* `records_packed_layout`: on inputs with clean routing work, stored registers and bank scratch,
  one-hot entry and group indicators, the indicators of the outer label and a clean load wire, and
  a clean parent register, the circuit applies the destination phase of the indicated group, with
  the records `teleWeights (R w)` of the single packed consumption. The only hypotheses are the
  bank (`IsBank`) and the routing tests (`BatchW.Tests`).
* `counts_packed_layout`: Toffoli and operation counts of the same circuit, with the reads of the
  routing settings and of the correction kept separate, and of its elementary circuit.
* `records_packed_layout_dec`, `counts_packed_layout_dec`: the indicators of the outer label are
  decoded from the label before the supply and erased after it, so the input needs only clean
  indicator and load wires; both directions of the decoder are counted.
* `card_PkW`: the number of wires.
* `packed_endpoint`: one elementary circuit (`packedCirc`) with its records, elementary gates, the
  worst-record Toffoli count, the operation count and the number of wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Supply

open Parity Bank

/-! ### The events: the stored matrices of all triples -/

/-- The number of stored matrices of `H` triples, `(q² + 2q) H`. -/
abbrev nEv (q H : ℕ) : ℕ := H * (q * q + (q + q))

/-- The stored matrices of one triple, numbered. -/
def encFin (q : ℕ) : Enc q ≃ Fin (q * q + (q + q)) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv

/-- **The events**: event `e` is the stored matrix `(evE e).2` of the triple `(evE e).1`. -/
def evE (q H : ℕ) : Fin (nEv q H) ≃ Fin H × Enc q :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (encFin q).symm)

lemma evE_inj {q H : ℕ} {e e' : Fin (nEv q H)} (h1 : (evE q H e).1 = (evE q H e').1)
    (h2 : (evE q H e).2 = (evE q H e').2) : e = e' :=
  (evE q H).injective (Prod.ext h1 h2)

/-! ### The layout -/

section Layout

variable (Lx M q H w Rb nA : ℕ)

/-- **The packed bank**: the `(q² + 2q) H` events of width `w`, tiles of size `w`, one tile per
event, no index registers, `nA` shared routing ancillas. -/
abbrev PkB : Type := BatchW (nEv q H) (fun _ => w) M Rb w (nEv q H) 0 nA

/-- The bank's own wires: tile row ports, tile column ports, the two banks and the shared routing
ancillas. -/
abbrev PkS : Type :=
  (Fin (nEv q H) × Fin w) ⊕ (Fin (nEv q H) × Fin w) ⊕ (Fin Rb × Fin w) ⊕ (Fin Rb × Fin w) ⊕
    Fin nA

/-- **The wires**: the supply's registers (label = outer label and group indicators), the bank's
own wires, the parent register and the correction workspace (label indicators, load wire). -/
abbrev PkW : Type :=
  Reg (Lx + M) q H w ⊕ (PkS q H w Rb nA ⊕ (Fin (Rb * w + Rb * w) ⊕ (Bits (Fin Lx) ⊕ Unit)))

instance : DecidableEq (PkS q H w Rb nA) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)))
instance : Fintype (PkS q H w Rb nA) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance)))
instance : DecidableEq (PkW Lx M q H w Rb nA) :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)))
instance : Fintype (PkW Lx M q H w Rb nA) :=
  @instFintypeSum _ _ inferInstance
    (@instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ inferInstance (@instFintypeSum _ _ inferInstance inferInstance)))

/-- The supply's registers on the layout. -/
def plW : Wires (PkW Lx M q H w Rb nA) (Lx + M) q H w := ⟨Sum.inl, Sum.inl_injective⟩

/-- **The placement of the bank**: event ports on the halves of the stored registers, group
indicators on those of the supply's label, scratch on the bank's own wires. -/
def plF : PkB M q H w Rb nA → PkW Lx M q H w Rb nA
  | .portA e i => (plW Lx M q H w Rb nA).sW (evE q H e).1 (evE q H e).2 (Fin.castAdd w i)
  | .portB e i => (plW Lx M q H w Rb nA).sW (evE q H e).1 (evE q H e).2 (Fin.natAdd w i)
  | .ind a => (plW Lx M q H w Rb nA).indG a
  | .tA t i => .inr (.inl (.inl (t, i)))
  | .tB t i => .inr (.inl (.inr (.inl (t, i))))
  | .iL _ k => k.elim0
  | .iR _ k => k.elim0
  | .bL r i => .inr (.inl (.inr (.inr (.inl (r, i)))))
  | .bR r i => .inr (.inl (.inr (.inr (.inr (.inl (r, i))))))
  | .anc g => .inr (.inl (.inr (.inr (.inr (.inr g)))))

/-- The parent register. -/
def plR (i : Fin (Rb * w + Rb * w)) : PkW Lx M q H w Rb nA := .inr (.inr (.inl i))

/-- The indicators of the outer label. -/
def plE (a : Bits (Fin Lx)) : PkW Lx M q H w Rb nA := .inr (.inr (.inr (.inl a)))

/-- The load wire of the corrections. -/
def plT : PkW Lx M q H w Rb nA := .inr (.inr (.inr (.inr ())))

end Layout

section Wiring

variable {Lx M q H w Rb nA : ℕ}

/-- Every wire of the two banks is a wire of the bank's placement. -/
lemma bankReg_mem {H' : ℕ} {w' : Fin H' → ℕ} {M' R' q' h' K' ng : ℕ} {κ : Type*}
    (f : BatchW H' w' M' R' q' h' K' ng → κ) (j : Fin (R' * q' + R' * q')) :
    ∃ x, BatchW.bankReg f j = f x := by
  refine Fin.addCases (fun i => ⟨BatchW.bankL i, ?_⟩) (fun i => ⟨BatchW.bankR i, ?_⟩) j
  · simp only [BatchW.bankReg, Fin.append_left, Function.comp_apply]
  · simp only [BatchW.bankReg, Fin.append_right, Function.comp_apply]

lemma castAdd_ne_natAdd {n : ℕ} (i i' : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n i' := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

lemma plF_injective : Function.Injective (plF Lx M q H w Rb nA) := by
  intro x y hxy
  have hsW : ∀ {c c' : Fin H} {k k' : Enc q} {β β' : Fin (w + w)},
      (plW Lx M q H w Rb nA).sW c k β = (plW Lx M q H w Rb nA).sW c' k' β' →
        c = c' ∧ k = k' ∧ β = β' := fun h => (plW Lx M q H w Rb nA).sW_inj h
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | portA e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' =>
      obtain ⟨h1, h2, h3⟩ := hsW hxy
      obtain rfl := evE_inj h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | portB e' i' => exact absurd (hsW hxy).2.2 (castAdd_ne_natAdd _ _)
    | _ => simp [plF, plW, Wires.sW, Wires.indG, Wires.lab] at hxy
  | portB e i =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | portA e' i' => exact absurd (hsW hxy).2.2.symm (castAdd_ne_natAdd _ _)
    | portB e' i' =>
      obtain ⟨h1, h2, h3⟩ := hsW hxy
      obtain rfl := evE_inj h1 h2
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val h3)
      rfl
    | _ => simp [plF, plW, Wires.sW, Wires.indG, Wires.lab] at hxy
  | _ =>
    cases y with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | _ => simp_all [plF, plW, Wires.sW, Wires.indG, Wires.lab]

lemma plF_portA (e : Fin (nEv q H)) (i : Fin w) :
    plF Lx M q H w Rb nA (BatchW.portA e i) =
      (plW Lx M q H w Rb nA).sW (evE q H e).1 (evE q H e).2 (Fin.castAdd w i) := rfl

lemma plF_portB (e : Fin (nEv q H)) (i : Fin w) :
    plF Lx M q H w Rb nA (BatchW.portB e i) =
      (plW Lx M q H w Rb nA).sW (evE q H e).1 (evE q H e).2 (Fin.natAdd w i) := rfl

lemma plF_ind (a : Fin M) :
    plF Lx M q H w Rb nA (BatchW.ind a) = (plW Lx M q H w Rb nA).indG a := rfl

/-- The bank's scratch avoids the supply's registers. -/
lemma plF_scr (b : PkB M q H w Rb nA) (hA : ∀ e i, b ≠ BatchW.portA e i)
    (hB : ∀ e i, b ≠ BatchW.portB e i) (hI : ∀ a, b ≠ BatchW.ind a)
    (x : Reg (Lx + M) q H w) : plF Lx M q H w Rb nA b ≠ (plW Lx M q H w Rb nA).e x := by
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp [plF, plW]

/-- The bank avoids the parent register. -/
lemma plF_ne_plR (x : PkB M q H w Rb nA) (i : Fin (Rb * w + Rb * w)) :
    plF Lx M q H w Rb nA x ≠ plR Lx M q H w Rb nA i := by
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp [plF, plR, plW, Wires.sW, Wires.indG, Wires.lab]

/-- The bank avoids the correction workspace. -/
lemma plF_ne_plE (x : PkB M q H w Rb nA) (a : Bits (Fin Lx)) :
    plF Lx M q H w Rb nA x ≠ plE Lx M q H w Rb nA a := by
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp [plF, plE, plW, Wires.sW, Wires.indG, Wires.lab]

lemma plF_ne_plT (x : PkB M q H w Rb nA) : plF Lx M q H w Rb nA x ≠ plT Lx M q H w Rb nA := by
  cases x with
  | iL _ k => exact k.elim0
  | iR _ k => exact k.elim0
  | _ => simp [plF, plT, plW, Wires.sW, Wires.indG, Wires.lab]

lemma plR_outside : (plW Lx M q H w Rb nA).Outside (plR Lx M q H w Rb nA) := by
  intro i a
  simp [plR, plW]

lemma labX_ne_plR (i : Fin Lx) (k : Fin (Rb * w + Rb * w)) :
    (plW Lx M q H w Rb nA).labX i ≠ plR Lx M q H w Rb nA k := by
  simp [Wires.labX, Wires.lab, plW, plR]

/-- The wires of the consumption: the parent register is injective, avoids the banks and the
outer label. -/
lemma plFeedWires :
    FeedWires (plR Lx M q H w Rb nA) (BatchW.bankReg (plF Lx M q H w Rb nA))
      (plW Lx M q H w Rb nA).labX where
  hr := fun i j h => by simpa [plR] using h
  hro := fun i j h => by
    obtain ⟨x, hx⟩ := bankReg_mem (plF Lx M q H w Rb nA) j
    exact plF_ne_plR x i (hx.symm.trans h.symm)
  hlr := labX_ne_plR

/-- The correction condition reads only the outer label and the correction workspace, none of
which is a wire of the bank. -/
lemma indep_goodInd_bank : Indep (fun v => ∃ x, plF Lx M q H w Rb nA x = v)
    (GoodInd (plW Lx M q H w Rb nA).labX (plE Lx M q H w Rb nA) (plT Lx M q H w Rb nA)) := by
  intro z z' hzz
  have hl : z ∘ (plW Lx M q H w Rb nA).labX = z' ∘ (plW Lx M q H w Rb nA).labX := by
    funext i
    apply hzz
    rintro ⟨x, hx⟩
    cases x with
    | iL _ k => exact k.elim0
    | iR _ k => exact k.elim0
    | ind a =>
      have := (plW Lx M q H w Rb nA).inj hx
      simp only [Sum.inl.injEq] at this
      have h2 := congrArg Fin.val this
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
      omega
    | _ => simp [plF, plW, Wires.sW, Wires.labX, Wires.lab] at hx
  have he : ∀ a, z (plE Lx M q H w Rb nA a) = z' (plE Lx M q H w Rb nA a) :=
    fun a => hzz _ fun ⟨x, hx⟩ => plF_ne_plE x a hx
  have ht : z (plT Lx M q H w Rb nA) = z' (plT Lx M q H w Rb nA) :=
    hzz _ fun ⟨x, hx⟩ => plF_ne_plT x hx
  simp only [GoodInd, hl, he, ht]

/-- The correction condition does not read the supply's own registers. -/
lemma indep_goodInd_own : Indep (plW Lx M q H w Rb nA).Own
    (GoodInd (plW Lx M q H w Rb nA).labX (plE Lx M q H w Rb nA) (plT Lx M q H w Rb nA)) := by
  intro z z' hzz
  have hl : z ∘ (plW Lx M q H w Rb nA).labX = z' ∘ (plW Lx M q H w Rb nA).labX := by
    funext i
    apply hzz
    rintro ⟨a, ha⟩
    simp [plW, Wires.labX, Wires.lab] at ha
  have he : ∀ a, z (plE Lx M q H w Rb nA a) = z' (plE Lx M q H w Rb nA a) :=
    fun a => hzz _ fun ⟨b, hb⟩ => by simp [plW, plE] at hb
  have ht : z (plT Lx M q H w Rb nA) = z' (plT Lx M q H w Rb nA) :=
    hzz _ fun ⟨b, hb⟩ => by simp [plW, plT] at hb
  simp only [GoodInd, hl, he, ht]

end Wiring

/-! ### The packed consumption on the layout -/

section Packed

variable {Lx M q H w Rb : ℕ}

/-- The pending state supplied by the parent: the dense bank matrix of the outer label, with
every group. -/
noncomputable def packedQ (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (u : Bits (Fin Lx)) :
    Matrix (Fin (Rb * w + Rb * w)) (Fin (Rb * w + Rb * w)) (ZMod 2) :=
  blockQ (BatchW.Fhat (oneTile (nEv q H) w hw) m (bankData (evE q H) G u))

/-- **The packed consumption on the layout**, with the indicator-loaded correction. -/
noncomputable def plFeed (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Circ (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb)) :=
  packedFeed (oneTile (nEv q H) w hw) m rt (plF Lx M q H w Rb (BatchW.ancN rt.k Rb))
    (plR Lx M q H w Rb (BatchW.ancN rt.k Rb))
    (Circ.feedCorr (plE Lx M q H w Rb (BatchW.ancN rt.k Rb)) (plT Lx M q H w Rb
      (BatchW.ancN rt.k Rb)) (BatchW.bankReg (plF Lx M q H w Rb (BatchW.ancN rt.k Rb)))
      (packedQ hw G m))

/-- **The supply with the packed parent, on one layout.** For a bank `m` and a routing graph that
passes its tests, on inputs with clean routing work, stored registers and bank scratch, one-hot
entry and group indicators, the indicators of the outer label with a clean load wire, and a clean
parent register, the Hadamards on the destination pairs and the supply with the packed consumption
apply the destination phase of the indicated group, with the records `teleWeights (R w)` of the
single packed consumption. -/
theorem records_packed_layout (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m) (rt : Router Rb (nEv q H))
    (hrt : BatchW.Tests m rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E : Matrix (Bits (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 →
      ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).Clean z ∧
          ∃ s, ∀ p, z ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb (BatchW.ancN rt.k Rb) = bzero ∧
        GoodInd (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
          (plE Lx M q H w Rb (BatchW.ancN rt.k Rb)) (plT Lx M q H w Rb (BatchW.ancN rt.k Rb)) z ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb (BatchW.ancN rt.k Rb))) :
    RecordsAre
      ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt)))
      (selQ (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
          (plR Lx M q H w Rb (BatchW.ancN rt.k Rb)) (packedQ hw G m) *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb (BatchW.ancN rt.k Rb))) * E)
      (phOp ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).destPh (grpData G)) *
        (Circ.listOp (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY * E))
      1 (teleWeights (Rb * w)) :=
  (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).records_states_packed (evE q H) G
    (oneTile (nEv q H) w hw) m hm rt hrt hw plF_injective plF_portA plF_portB plF_ind
    (fun b hA hB hI x => plF_scr b hA hB hI x) plF_ne_plR plR_outside plFeedWires
    (feedCorr_valid (fun k => by
      obtain ⟨x, hx⟩ := bankReg_mem (plF Lx M q H w Rb (BatchW.ancN rt.k Rb)) k
      rw [hx]
      exact plF_ne_plT x) (fun a => by simp [plE, plT]))
    indep_goodInd_bank indep_goodInd_own hE

/-- **Counts of the same circuit.** Toffoli gates: the flag reads of the copies and of their
reversal (`2 · 2wH(3q²+2q)`) and the two scatters of the bank preparation in both directions
(`2 · 2w(2k 2^k + 3R)`); the correction has none. Operations, as a sum of parts: the Hadamards on
the destination pairs (`6Hw`); the flags and copies with their reversal; the copies into the tile
ports and the scatters in both directions; the reads of the routing settings from the group
indicators in both directions (`2 M N_a`); the consumption of the `2Rw` parent qubits; and the
correction, which reads the `2^{Lx}` label indicators once for each of its `2Rw + 1` bits
(`(2Rw+1)(2 · 2^{Lx} + 1)`). The elementary circuit has the same records, no more Toffoli gates
and at most three times the operations. -/
theorem counts_packed_layout (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) ∧
      ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).opCount ≤
        H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * w + Rb * w) + (Rb * w + Rb * w + 1) * (2 * 2 ^ Lx + 1))) ∧
      (Circ.legal ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt)))).Elem ∧
      (Circ.legal ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt)))).tofCount ≤
        2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) ∧
      (Circ.legal ((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
        ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt)))).opCount ≤
        3 * (H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * w + Rb * w) + (Rb * w + Rb * w + 1) * (2 * 2 ^ Lx + 1)))) := by
  have h := (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).counts_states_packed
    (oneTile (nEv q H) w hw) m rt (plF Lx M q H w Rb (BatchW.ancN rt.k Rb))
    (plR Lx M q H w Rb (BatchW.ancN rt.k Rb))
    (Circ.feedCorr (plE Lx M q H w Rb (BatchW.ancN rt.k Rb))
      (plT Lx M q H w Rb (BatchW.ancN rt.k Rb))
      (BatchW.bankReg (plF Lx M q H w Rb (BatchW.ancN rt.k Rb))) (packedQ hw G m))
    (B := (Rb * w + Rb * w + 1) * (2 * 2 ^ Lx + 1)) (T := 0)
    (fun s => length_feedCorr_le _ _ s)
    (fun s => by
      rw [Nat.le_zero]
      apply List.sum_eq_zero
      intro n hn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
      exact feedCorr_noT s g hg)
    (fun s => Wires.feedCorr_noT' _ _ _ _ s)
  simp only [add_zero] at h
  exact h

/-! ### The label indicators decoded and erased around the supply -/

lemma destPh_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} (W : Wires ι L q H w)
    (F : Data L q H w) {z z' : Bits ι} (h : ∀ x, z (W.e x) = z' (W.e x)) :
    W.destPh F z = W.destPh F z' := by
  have hl : z ∘ W.lab = z' ∘ W.lab := funext fun i => h _
  unfold Wires.destPh
  simp only [hl, Wires.pI, Wires.yW, h]

/-- The decoder of the outer label into its indicators. -/
noncomputable def plDec (nA : ℕ) : List (Gate (PkW Lx M q H w Rb nA)) :=
  Circ.decoder Lx (plW Lx M q H w Rb nA).labX (plE Lx M q H w Rb nA)

/-- **Decoding the outer label around a supply on the layout.** If a supply circuit `c` (with the
Hadamards on the destination pairs) has the records `γ` on every input with clean routing work,
one-hot entry indicators, a clean parent register, the indicators of the outer label with a clean
load wire and good bank scratch, then between the decoder of the outer label and its reversal it
has the same records on inputs with clean indicator and load wires instead. -/
theorem records_dec_wrap {nA : ℕ} (c : Circ (PkW Lx M q H w Rb nA))
    (Q : Bits (Fin Lx) → Matrix (Fin (Rb * w + Rb * w)) (Fin (Rb * w + Rb * w)) (ZMod 2))
    (F : Data (Lx + M) q H w) {γ : List ℝ} {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hrec : ∀ E : Matrix (Bits (PkW Lx M q H w Rb nA)) Kc ℂ, (∀ z k, E z k ≠ 0 →
      ((plW Lx M q H w Rb nA).Clean z ∧
          ∃ s, ∀ p, z ((plW Lx M q H w Rb nA).pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb nA = bzero ∧
        GoodInd (plW Lx M q H w Rb nA).labX (plE Lx M q H w Rb nA) (plT Lx M q H w Rb nA) z ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb nA)) →
      RecordsAre ((Circ.ofList (plW Lx M q H w Rb nA).hY).seq ((plW Lx M q H w Rb nA).circ c))
        (selQ (plW Lx M q H w Rb nA).labX (plR Lx M q H w Rb nA) Q *
          Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * E)
        (phOp ((plW Lx M q H w Rb nA).destPh F) *
          (Circ.listOp (plW Lx M q H w Rb nA).hY * E)) 1 γ)
    {E₀ : Matrix (Bits (PkW Lx M q H w Rb nA)) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      ((plW Lx M q H w Rb nA).Clean z ∧
          ∃ s, ∀ p, z ((plW Lx M q H w Rb nA).pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb nA = bzero ∧
        (∀ a, z (plE Lx M q H w Rb nA a) = false) ∧ z (plT Lx M q H w Rb nA) = false ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb nA)) :
    RecordsAre
      ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb) nA)).seq
        (((Circ.ofList (plW Lx M q H w Rb nA).hY).seq ((plW Lx M q H w Rb nA).circ c)).seq
          (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
            nA).reverse)))
      (selQ (plW Lx M q H w Rb nA).labX (plR Lx M q H w Rb nA) Q *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * E₀)
      (phOp ((plW Lx M q H w Rb nA).destPh F) * (Circ.listOp (plW Lx M q H w Rb nA).hY * E₀))
      1 γ := by
  set W := plW Lx M q H w Rb nA with hWdef
  set dec := plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb) nA with hdec
  have hcl : ∀ g ∈ dec, Circ.Classical g := Circ.decoder_classical _ _ _
  have hclr : ∀ g ∈ dec.reverse, Circ.Classical g := Circ.classical_reverse hcl
  have heinj : Function.Injective (plE Lx M q H w Rb nA) := fun a b h => by simpa [plE] using h
  have hxe : ∀ i a, W.labX i ≠ plE Lx M q H w Rb nA a := fun i a => by
    simp [hWdef, plW, plE, Wires.labX, Wires.lab]
  -- the decoder changes only the label indicators
  have hfr : ∀ z v, (∀ a, plE Lx M q H w Rb nA a ≠ v) → Circ.listFn dec z v = z v :=
    fun z v hv => listFn_decoder_of_not _ _ z v hv
  have hfrr : ∀ z v, (∀ a, plE Lx M q H w Rb nA a ≠ v) → Circ.listFn dec.reverse z v = z v :=
    fun z v hv => listFn_decoder_rev_of_not _ _ z v hv
  have hEW : ∀ a x, plE Lx M q H w Rb nA a ≠ W.e x := fun a x => by simp [hWdef, plW, plE]
  have hER : ∀ a j, plE Lx M q H w Rb nA a ≠ plR Lx M q H w Rb nA j := fun a j => by
    simp [plE, plR]
  have hframe : Circ.Frame dec
      (fun v => (∃ i, W.labX i = v) ∨ ∃ a, plE Lx M q H w Rb nA a = v) :=
    Circ.decoder_frame _ _ _
  have hframer : Circ.Frame dec.reverse
      (fun v => (∃ i, W.labX i = v) ∨ ∃ a, plE Lx M q H w Rb nA a = v) :=
    fun g hg => hframe g (List.mem_reverse.1 hg)
  -- the decoder commutes with the parent's pending state
  have hpar : Circ.listOp dec * (selQ W.labX (plR Lx M q H w Rb nA) Q *
      Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA))) =
      selQ W.labX (plR Lx M q H w Rb nA) Q *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * Circ.listOp dec := by
    have h1 : selQ W.labX (plR Lx M q H w Rb nA) Q * Circ.listOp dec =
        Circ.listOp dec * selQ W.labX (plR Lx M q H w Rb nA) Q := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn dec z ∘ W.labX = z ∘ W.labX :=
        funext fun i => hfr z _ fun a h => hxe i a h.symm
      have e2 : Circ.listFn dec z ∘ plR Lx M q H w Rb nA = z ∘ plR Lx M q H w Rb nA :=
        funext fun j => hfr z _ fun a h => hER a j h
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * Circ.listOp dec =
        Circ.listOp dec * Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) :=
      listOp_comm_of_disjoint (frame_hReg _) hframe fun v ⟨j, hj⟩ h => by
        rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
        · exact labX_ne_plR i j (hi.trans hj.symm)
        · exact hER a j (ha.trans hj.symm)
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the decoded input
  have hE' : ∀ z k, (Circ.listOp dec * E₀) z k ≠ 0 →
      (W.Clean z ∧ ∃ s, ∀ p, z (W.pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb nA = bzero ∧
        GoodInd W.labX (plE Lx M q H w Rb nA) (plT Lx M q H w Rb nA) z ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb nA) := by
    intro z k hz
    obtain ⟨z₀, rfl, hz₀⟩ := supp_classical hcl hz
    obtain ⟨⟨hC, s, hs⟩, hr0, he0, ht0, hG⟩ := hE z₀ k hz₀
    have hW : ∀ x, Circ.listFn dec z₀ (W.e x) = z₀ (W.e x) :=
      fun x => hfr z₀ _ fun a h => hEW a x h
    obtain ⟨hd1, -⟩ := Circ.listFn_decoder Lx W.labX (plE Lx M q H w Rb nA) heinj hxe z₀ he0
    have hlab : Circ.listFn dec z₀ ∘ W.labX = z₀ ∘ W.labX := funext fun i => hW _
    refine ⟨⟨?_, s, fun p => (hW _).trans (hs p)⟩, ?_, ⟨fun a => ?_, ?_⟩, ?_⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hC
      exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
        fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
        fun c k' β => (hW _).trans (c5 c k' β)⟩
    · funext j
      rw [Function.comp_apply, hfr z₀ _ fun a h => hER a j h]
      exact congrFun hr0 j
    · rw [hlab]
      exact hd1 a
    · rw [hfr z₀ _ fun a h => by simp [plE, plT] at h]
      exact ht0
    · have hf : Circ.listFn dec z₀ ∘ plF Lx M q H w Rb nA = z₀ ∘ plF Lx M q H w Rb nA :=
        funext fun x => hfr z₀ _ fun a h => plF_ne_plE x a h.symm
      rw [hf]
      exact hG
  have h1 := RecordsAre.seq_ofList (gs := dec.reverse) (hrec _ hE')
  have hin : selQ W.labX (plR Lx M q H w Rb nA) Q *
      Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * (Circ.listOp dec * E₀) =
      Circ.listOp dec * (selQ W.labX (plR Lx M q H w Rb nA) Q *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb nA)) * E₀) := by
    rw [← Matrix.mul_assoc (Circ.listOp dec), hpar]
    simp only [Matrix.mul_assoc]
  have h2 := RecordsAre.ofList_seq (gs := dec) (h1.congr_in hin)
  refine h2.congr_out ?_
  -- the reversed decoder passes the destination phase and the Hadamards
  have hph : Circ.listOp dec.reverse * phOp (W.destPh F) =
      phOp (W.destPh F) * Circ.listOp dec.reverse := by
    unfold phOp
    refine (comm_mono_id_classical hclr fun z => ?_).symm
    exact congrArg sgn (destPh_congr W F fun x => hfrr z _ fun a h => hEW a x h)
  have hhY : Circ.listOp dec.reverse * Circ.listOp W.hY =
      Circ.listOp W.hY * Circ.listOp dec.reverse :=
    listOp_comm_of_disjoint hframer W.hY_frame fun v h ⟨b, hb⟩ => by
      rcases h with ⟨i, hi⟩ | ⟨a, ha⟩
      · rw [← hb] at hi
        have := W.inj hi
        simp at this
      · exact hEW a _ (ha.trans hb.symm)
  rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hph, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Circ.listOp dec.reverse), hhY, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Circ.listOp dec.reverse), listOp_rev_mul_self hcl, Matrix.one_mul]

/-- **The supply with the packed parent between the decoder of the outer label and its
reversal.** The indicators of the outer label used by the corrections are computed from the
label before the supply and erased after it; the input needs only clean indicator and load
wires. The records are those of `records_packed_layout`. -/
theorem records_packed_layout_dec (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m) (rt : Router Rb (nEv q H))
    (hrt : BatchW.Tests m rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).Clean z ∧
          ∃ s, ∀ p, z ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (plE Lx M q H w Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z (plT Lx M q H w Rb (BatchW.ancN rt.k Rb)) = false ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb (BatchW.ancN rt.k Rb))) :
    RecordsAre
      ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
          (BatchW.ancN rt.k Rb))).seq
        (((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
          ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).seq
          (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
            (BatchW.ancN rt.k Rb)).reverse)))
      (selQ (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
          (plR Lx M q H w Rb (BatchW.ancN rt.k Rb)) (packedQ hw G m) *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb (BatchW.ancN rt.k Rb))) * E₀)
      (phOp ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).destPh (grpData G)) *
        (Circ.listOp (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY * E₀))
      1 (teleWeights (Rb * w)) :=
  records_dec_wrap (plFeed hw G m rt) (packedQ hw G m) (grpData G)
    (fun _ hE' => records_packed_layout hw G m hm rt hrt hE') hE

/-- **Counts of the decoded circuit**: those of `counts_packed_layout` and the decoder of the
outer label with its reversal (`2(2^{Lx} - 1)` Toffoli gates, `2(2^{Lx+1} - 1)` operations), and of
its elementary circuit. -/
theorem counts_packed_layout_dec (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
          (BatchW.ancN rt.k Rb))).seq
        (((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
          ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).seq
          (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
            (BatchW.ancN rt.k Rb)).reverse))).tofCount ≤
        2 * (2 ^ Lx - 1) + (2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) ∧
      ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
          (BatchW.ancN rt.k Rb))).seq
        (((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
          ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).seq
          (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
            (BatchW.ancN rt.k Rb)).reverse))).opCount ≤
        2 * (2 ^ (Lx + 1) - 1) + (H * 3 * (w + w) +
          2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * w + Rb * w) + (Rb * w + Rb * w + 1) * (2 * 2 ^ Lx + 1)))) ∧
      (Circ.legal ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
          (BatchW.ancN rt.k Rb))).seq
        (((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
          ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).seq
          (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
            (BatchW.ancN rt.k Rb)).reverse)))).Elem := by
  obtain ⟨ht, ho, -, -, -⟩ := counts_packed_layout (Lx := Lx) hw G m rt
  have hdt := XorLk.tof_decoder Lx (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
    (plE Lx M q H w Rb (BatchW.ancN rt.k Rb))
  have hdl := Circ.length_decoder Lx (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
    (plE Lx M q H w Rb (BatchW.ancN rt.k Rb))
  have hcl := Circ.decoder_classical Lx (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
    (plE Lx M q H w Rb (BatchW.ancN rt.k Rb))
  refine ⟨?_, ?_, ?_⟩
  · rw [Circ.tofCount_seq, Circ.tofCount_seq, Circ.tofCount_ofList, Circ.tofCount_ofList,
      List.map_reverse, List.sum_reverse]
    unfold plDec
    omega
  · rw [Circ.opCount_seq, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount_ofList,
      List.length_reverse]
    unfold plDec
    omega
  · apply Circ.elem_legal
    have hfN : (plFeed hw G m rt).NoT :=
      Wires.noT_packedFeed _ _ _ _ _ _ fun s => Wires.feedCorr_noT' _ _ _ _ s
    refine (Circ.noT_ofList fun g hg => (hcl g hg).noT).seq
      (((Circ.noT_ofList fun g hg => ?_).seq
        ((Circ.noT_ofList fun g hg => ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).fwd_elem g
          hg).noT).seq (hfN.seq (Circ.noT_ofList fun g hg =>
            ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).fwd_elem g
              (List.mem_reverse.1 hg)).noT)))).seq
        (Circ.noT_ofList fun g hg => (hcl g (List.mem_reverse.1 hg)).noT))
    obtain ⟨v, rfl⟩ := (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY_gates g hg
    trivial

end Packed

/-! ### The number of wires -/

/-- **The number of wires of the layout**: the supply's registers (outer label and group
indicators, entry indicators, flags, destination pairs and stored registers), the bank's tile
ports, banks and routing ancillas, the parent register and the correction workspace. -/
theorem card_PkW (Lx M q H w Rb nA : ℕ) :
    Fintype.card (PkW Lx M q H w Rb nA) =
      (Lx + M + 3 * (q * q) + 2 * q + H * 3 * (w + w) + nEv q H * (w + w)) +
        (2 * (nEv q H * w) + 2 * (Rb * w) + nA) + (Rb * w + Rb * w) + (2 ^ Lx + 1) := by
  simp only [PkW, PkS, Reg, Enc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, Fintype.card_fun, Fintype.card_bool]
  ring

/-! ### One elementary circuit -/

section Endpoint

variable {Lx M q H w Rb : ℕ}

/-- The elementary circuit of the supply with the packed parent on the layout, with the outer
label decoded into its indicators before and erased after. -/
noncomputable def packedCirc (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Circ (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb)) :=
  Circ.legal ((Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
      (BatchW.ancN rt.k Rb))).seq
    (((Circ.ofList (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY).seq
      ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).circ (plFeed hw G m rt))).seq
      (Circ.ofList (plDec (Lx := Lx) (M := M) (q := q) (H := H) (w := w) (Rb := Rb)
        (BatchW.ancN rt.k Rb)).reverse)))

/-- **The supply with one packed parent, as one elementary circuit on one layout.** For a bank
and a routing graph that passes its tests: the records (the destination phase of the indicated
group, with `teleWeights (R w)` from the single packed consumption), elementary gates, the
worst-record Toffoli count, the operation count and the number of wires, all of the same circuit.
In the counts, `2(2^{Lx} - 1)` and `2(2^{Lx+1} - 1)` are the decoder of the outer label in both
directions, `2wH(3q²+2q)` the flag reads of the copies in each direction, `2w(2k 2^k + 3R)` the
scatters of the bank preparation in each direction, `2 M N_a` the reads of the routing settings
in both directions, and `(2Rw + 1)(2 · 2^{Lx} + 1)` the reads of the correction. -/
theorem packed_endpoint (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m) (rt : Router Rb (nEv q H))
    (hrt : BatchW.Tests m rt) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb))) Kc ℂ}
    (hE : ∀ z k, E₀ z k ≠ 0 →
      ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).Clean z ∧
          ∃ s, ∀ p, z ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).pI p) = decide (p = s)) ∧
        z ∘ plR Lx M q H w Rb (BatchW.ancN rt.k Rb) = bzero ∧
        (∀ a, z (plE Lx M q H w Rb (BatchW.ancN rt.k Rb) a) = false) ∧
        z (plT Lx M q H w Rb (BatchW.ancN rt.k Rb)) = false ∧
        BatchW.Good (z ∘ plF Lx M q H w Rb (BatchW.ancN rt.k Rb))) :
    RecordsAre (packedCirc hw G m rt)
      (selQ (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).labX
          (plR Lx M q H w Rb (BatchW.ancN rt.k Rb)) (packedQ hw G m) *
        Circ.listOp (Circ.hReg (plR Lx M q H w Rb (BatchW.ancN rt.k Rb))) * E₀)
      (phOp ((plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).destPh (grpData G)) *
        (Circ.listOp (plW Lx M q H w Rb (BatchW.ancN rt.k Rb)).hY * E₀))
      1 (teleWeights (Rb * w)) ∧
    (packedCirc hw G m rt).Elem ∧
    (packedCirc hw G m rt).tofCount ≤
      2 * (2 ^ Lx - 1) + (2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
        2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) ∧
    (packedCirc hw G m rt).opCount ≤
      3 * (2 * (2 ^ (Lx + 1) - 1) + (H * 3 * (w + w) +
        2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) +
          (3 * (Rb * w + Rb * w) + (Rb * w + Rb * w + 1) * (2 * 2 ^ Lx + 1))))) ∧
    Fintype.card (PkW Lx M q H w Rb (BatchW.ancN rt.k Rb)) =
      (Lx + M + 3 * (q * q) + 2 * q + H * 3 * (w + w) + nEv q H * (w + w)) +
        (2 * (nEv q H * w) + 2 * (Rb * w) + BatchW.ancN rt.k Rb) + (Rb * w + Rb * w) +
        (2 ^ Lx + 1) := by
  obtain ⟨ht, ho, hel⟩ := counts_packed_layout_dec hw G m rt
  exact ⟨RecordsAre.legal_iff.2 (records_packed_layout_dec hw G m hm rt hrt hE), hel,
    (Circ.tofCount_legal_le _).trans ht, (Circ.opCount_legal_le _).trans
      (Nat.mul_le_mul_left 3 ho), card_PkW _ _ _ _ _ _ _⟩

end Endpoint

end Supply

end Graded
