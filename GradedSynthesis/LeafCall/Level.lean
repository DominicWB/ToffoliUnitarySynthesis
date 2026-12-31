import GradedSynthesis.LeafCall.Main
import GradedSynthesis.GNode.Level

/-!
# The large-leaf level

The large leaf is a graded node (Section 4 of the paper) whose children are microleaves: programs
are graded node programs `GProg h j (Fin bexp) (Bits (Fin K)) nb` whose child table holds unary
microleaf program strings, with child semantics `Micro.csemL` (Section 5.4).

**Fed calls.** The caller label is split, `Lz ⊕ Lw` (the reads of Section 7.5): `Lz` is never
decoded jointly with anything. Once per invocation the two parts are decoded *separately* into
one-hot indicator wires (`2^{|Lz|} + 2^{|Lw|}` wires, `KI`) and the two mode bits are loaded
(`smloadI`); the node's child table is then the **bilinear** table
`kidsL y = ⊕_{c,a} y(zi c) y(g a) kids(c, a)` of the indicators (`kidsB`), and every child call
is a fed large-leaf call (`LCallB.callAt`), valid for every label value. On the computed
indicators the bilinear table is the program's table (`kidsB_oneHot`).

* `leafConsume`: the consumption circuit of one large-leaf invocation, in `LCons` form;
* `leafLevel`: the large leaf as a `LevelImpl` (events `Fin |cs| × (Fin 3 × Fin 2)`: per piece
  execution one load and one unload event of width `wd ah al K`, both with the table matrix of
  the pooled alternatives of the colour);
* `leafLevel_triple`: its triple structure (the three executions of a piece consume events with
  the same matrix).

Section, lemma and equation numbers in this module refer to the paper; the construction with a
cubic amplification step is described in docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

noncomputable section

namespace Graded

namespace LeafCall

open Node Prog

/-! ### Bilinear child tables -/

section Kids

variable {h j K : ℕ} {LC Cz Ch : Type} [Fintype Cz] [Fintype Ch]

/-- **The bilinear child table**: `⊕_{c,a} y(zi c) y(g a) kids c a` (bitwise, mod 2). -/
def kidsB (zi : Cz → LC) (g : Ch → LC)
    (kids : Cz → Ch → Bits (FW h j) → Bits (FW h j) → Bits (Fin K)) (y : Bits LC) :
    Bits (FW h j) → Bits (FW h j) → Bits (Fin K) :=
  fun p r k => decide ((∑ c, ∑ a, bv (y (zi c)) * bv (y (g a)) * bv (kids c a p r k)) = 1)

/-- **On one-hot indicators the bilinear table is the table of the indicated pair.** -/
lemma kidsB_oneHot [DecidableEq Cz] [DecidableEq Ch] (zi : Cz → LC) (g : Ch → LC)
    (kids : Cz → Ch → Bits (FW h j) → Bits (FW h j) → Bits (Fin K)) (y : Bits LC) (c₀ : Cz)
    (a₀ : Ch) (hz : ∀ c, y (zi c) = decide (c₀ = c)) (hg : ∀ a, y (g a) = decide (a₀ = a)) :
    kidsB zi g kids y = kids c₀ a₀ := by
  funext p r k
  unfold kidsB
  simp only [hz, hg]
  rw [Finset.sum_eq_single c₀ (fun c _ hc => by
      apply Finset.sum_eq_zero
      intro a _
      rw [decide_eq_false (Ne.symm hc), bv_false, zero_mul, zero_mul]) (by simp),
    Finset.sum_eq_single a₀ (fun a _ ha => by
      rw [decide_eq_false (Ne.symm ha), bv_false, mul_zero, zero_mul]) (by simp)]
  rw [decide_eq_true rfl, decide_eq_true rfl, bv_true, one_mul, one_mul]
  exact decide_bv_eq_one _

end Kids

/-! ### Labels with indicator and mode wires -/

section Labels

variable (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]

/-- The indicator wires of a split label: the two parts decoded separately. -/
abbrev KI : Type := Bits (Fin (Fintype.card Lz)) ⊕ Bits (Fin (Fintype.card Lw))

/-- The node label with indicators and the two mode wires. -/
abbrev LCI : Type := ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ Fin 2

variable {Lz Lw}

/-- The label value of a pair of indicator positions. -/
def labOf (c : Bits (Fin (Fintype.card Lz))) (a : Bits (Fin (Fintype.card Lw))) :
    Bits (Lz ⊕ Lw) :=
  Sum.elim (c ∘ Fintype.equivFin Lz) (a ∘ Fintype.equivFin Lw)

/-- Column indicator wires. -/
def ziL (c : Bits (Fin (Fintype.card Lz))) : LCI Lz Lw := .inl (.inr (.inl c))
/-- Decoded indicator wires. -/
def gL (a : Bits (Fin (Fintype.card Lw))) : LCI Lz Lw := .inl (.inr (.inr a))
/-- The adjoint mode wire. -/
def waL : LCI Lz Lw := .inr 0

/-- The undecoded word inputs. -/
def inpZL : Lz → LCI Lz Lw := fun z => .inl (.inl (.inl z))
/-- The decoded word inputs: the decoded part of the label and the two mode wires. -/
def inpHL : Lw ⊕ Fin 2 → LCI Lz Lw := Sum.elim (fun w => .inl (.inl (.inr w))) Sum.inr

lemma labOf_oneHot (x : Bits (Lz ⊕ Lw)) :
    labOf ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm)
      ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm) = x := by
  funext v
  rcases v with v | v <;> simp [labOf]

end Labels

/-! ### The consumption circuit -/

section Consume

variable (bexp m K : ℕ) {h j : ℕ} (cs : List (Fin h → Bool)) {Mc : ℕ} (eA : AltG h j ≃ Fin Mc)
  (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al)

/-- The coefficient of a large-leaf call: both events carry the table matrix of the pooled
alternatives. -/
noncomputable def coeffL (tab : Fin Mc → Bits (Fin K)) (_ : Fin 2) :
    Matrix (Fin (wd ah al K)) (Fin (wd ah al K)) (ZMod 2) :=
  tableMatI eAd (fun ad => tab (eA (altOf ad)))

/-- Non-Clifford count of one fed call with `2^lz` column indicators. -/
noncomputable def tCL (lz : ℕ) : ℕ :=
  2 * (2 ^ ah + 2 ^ al) + 2 * (2 ^ al * K) + 6 * (Micro.ipL bexp m K).length +
    2 * ((wd ah al K + wd ah al K + 1) * (2 * (3 * 2 ^ lz)))

/-- Width of one fed call (besides the resources). -/
noncomputable def wCL : ℕ :=
  2 * 2 ^ ah + 2 ^ al + 2 * (2 ^ al * K) + K + Fintype.card (Micro.ScrM bexp m K) + 6

/-- Description size of one fed call with `2^lz` column and `2^lw` row indicators. -/
noncomputable def sCL (lz lw : ℕ) : ℕ :=
  2 * (2 ^ (ah + 1) + 2 ^ (al + 1) + 1) + 4 * wd ah al K +
    (2 * (2 ^ al * K) + 22 * (Micro.ipL bexp m K).length) +
    2 * (3 * (wd ah al K + wd ah al K) + 40 * (wd ah al K + wd ah al K + 1) ^ 3 * (2 ^ lz + 1) *
      (2 ^ lw + 1))

variable {Lz Lw : Type} [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]

/-- The bilinear child table of the node label. -/
def kidsL (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (y : Bits (LCI Lz Lw)) : Bits (FW h j) → Bits (FW h j) → Bits (Fin K) :=
  kidsB ziL gL (fun c a => (tgt (labOf c a)).1.kids) y

/-- **The fed call of time slot `t`.** -/
noncomputable def callB (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (t : Fin cs.length) : LCallB where
  bexp := bexp
  m := m
  K := K
  h := h
  j := j
  ah := ah
  al := al
  eAd := eAd
  LC := LCI Lz Lw
  fLC := inferInstance
  dLC := inferInstance
  Cz := Bits (Fin (Fintype.card Lz))
  fCz := inferInstance
  dCz := inferInstance
  Ch := Bits (Fin (Fintype.card Lw))
  fCh := inferInstance
  dCh := inferInstance
  zi := ziL
  g := gL
  wa := waL
  hzi := fun c c' hc => by simpa [ziL] using hc
  hg := fun a a' ha => by simpa [gL] using ha
  hzg := fun c a => by simp [ziL, gL]
  hzw := fun c => by simp [ziL, waL]
  hgw := fun a => by simp [gL, waL]
  P c a wv := altsG (tgt (labOf c a)).1.kids (colAtG cs t wv)

lemma tcB_callB (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (t : Fin cs.length) :
    (callB bexp m K cs nb ah al eAd tgt t).tcB = tCL bexp m K ah al (Fintype.card Lz) := by
  have hc : Fintype.card (Bits (Fin (Fintype.card Lz))) = 2 ^ Fintype.card Lz := by simp
  show 2 * (2 ^ ah + 2 ^ al) + 2 * (2 ^ al * K) + 6 * (Micro.ipL bexp m K).length +
    2 * ((wd ah al K + wd ah al K + 1) *
      (2 * (3 * Fintype.card (Bits (Fin (Fintype.card Lz)))))) = _
  rw [hc]
  rfl

lemma sB_callB (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (t : Fin cs.length) :
    (callB bexp m K cs nb ah al eAd tgt t).sB =
      sCL bexp m K ah al (Fintype.card Lz) (Fintype.card Lw) := by
  have hc : Fintype.card (Bits (Fin (Fintype.card Lz))) = 2 ^ Fintype.card Lz := by simp
  have hc' : Fintype.card (Bits (Fin (Fintype.card Lw))) = 2 ^ Fintype.card Lw := by simp
  show 2 * (2 ^ (ah + 1) + 2 ^ (al + 1) + 1) + 4 * wd ah al K +
    (2 * (2 ^ al * K) + 22 * (Micro.ipL bexp m K).length) +
    2 * (3 * (wd ah al K + wd ah al K) + 40 * (wd ah al K + wd ah al K + 1) ^ 3 *
      (Fintype.card (Bits (Fin (Fintype.card Lz))) + 1) *
      (Fintype.card (Bits (Fin (Fintype.card Lw))) + 1)) = _
  rw [hc, hc']
  rfl

/-- **The child calls of slot `t`** as fed large-leaf calls over the node label with its
indicators and mode wires. -/
@[irreducible] noncomputable def callAtL (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (t : Fin cs.length) :
    CallAt (Micro.csemL bexp m K) eA (fun _ : Fin 2 => wd ah al K) (coeffL K eA ah al eAd)
      (LCI Lz Lw) (fun y => altsG (kidsL bexp K nb tgt y) (colAtG cs t (y (inpHL (Sum.inr 0)))))
      (tCL bexp m K ah al (Fintype.card Lz) : ℝ) (wCL bexp m K ah al : ℝ)
      (sCL bexp m K ah al (Fintype.card Lz) (Fintype.card Lw) : ℝ) := by
  have hc := (callB bexp m K cs nb ah al eAd tgt t).callAt eA
  rw [tcB_callB, sB_callB] at hc
  exact hc

variable {bexp m K cs eA nb ah al eAd}

/-- The two mode bits of a target. -/
def modeL (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (k : Fin 2) (v : Bits (Lz ⊕ Lw)) : Bool :=
  if k = 0 then (tgt v).2.1 else (tgt v).2.2

/-- The indicators of a label value. -/
def indL (x : Bits (Lz ⊕ Lw)) : Bits (KI Lz Lw) :=
  Sum.elim (fun c => decide ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm = c))
    (fun a => decide ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm = a))

/-- The indicator decoders. -/
noncomputable def decKI (X : Type) [Fintype X] [DecidableEq X] : List (Gate (((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty))) :=
  Circ.decoder (Fintype.card Lz) (fun i => .inl (.inl (.inl ((Fintype.equivFin Lz).symm i))))
      (fun c => .inr (.inl (.inl c))) ++
    Circ.decoder (Fintype.card Lw) (fun i => .inl (.inl (.inr ((Fintype.equivFin Lw).symm i))))
      (fun a => .inr (.inl (.inr a)))

lemma decKI_classical (X : Type) [Fintype X] [DecidableEq X] : ∀ g ∈ decKI (Lz := Lz) (Lw := Lw) X, Circ.Classical g := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

lemma decKI_targets (X : Type) [Fintype X] [DecidableEq X] :
    ∀ g ∈ decKI (Lz := Lz) (Lw := Lw) X, ∀ v ∈ g.targets, ∃ q, v = Sum.inr (Sum.inl q) := by
  intro g hg v hv
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨c, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact ⟨_, rfl⟩
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact ⟨_, rfl⟩

lemma decKI_persistent (X : Type) [Fintype X] [DecidableEq X]
    (z : Bits (((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty))) (v : (Lz ⊕ Lw) ⊕ X) :
    Circ.listFn (decKI X) z (.inl v) = z (.inl v) := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  obtain ⟨q, hq⟩ := decKI_targets X g hg _ hv
  cases hq

/-- **The indicator decoders on clean ancillas.** -/
lemma decKI_clean (X : Type) [Fintype X] [DecidableEq X] (y : Bits ((Lz ⊕ Lw) ⊕ X)) :
    Circ.listFn (decKI X) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (indL (y ∘ Sum.inl)) fun _ => false) := by
  set z0 : Bits (((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty)) := Sum.elim y fun _ => false with hz0
  have hdZ := Circ.listFn_decoder (Fintype.card Lz)
    (fun i => (.inl (.inl (.inl ((Fintype.equivFin Lz).symm i))) :
      ((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty)))
    (fun c => .inr (.inl (.inl c))) (fun c c' h => by simpa using h)
    (fun i c => by simp) z0 (fun c => rfl)
  set z1 := Circ.listFn (Circ.decoder (Fintype.card Lz)
    (fun i => (.inl (.inl (.inl ((Fintype.equivFin Lz).symm i))) :
      ((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty)))
    (fun c => .inr (.inl (.inl c)))) z0 with hz1
  have hdH := Circ.listFn_decoder (Fintype.card Lw)
    (fun i => (.inl (.inl (.inr ((Fintype.equivFin Lw).symm i))) :
      ((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty)))
    (fun a => .inr (.inl (.inr a))) (fun a a' h => by simpa using h)
    (fun i a => by simp) z1 (fun a => by rw [hdZ.2 _ (fun c h => by simp at h)]; rfl)
  have hfin : Circ.listFn (decKI X) z0 = Circ.listFn (Circ.decoder (Fintype.card Lw)
      (fun i => (.inl (.inl (.inr ((Fintype.equivFin Lw).symm i))) :
        ((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty)))
      (fun a => .inr (.inl (.inr a)))) z1 := by
    rw [decKI, Circ.listFn_append, Function.comp_apply]
  rw [hfin]
  funext v
  rcases v with q | ((c | a) | e)
  · rw [hdH.2 _ (fun a h => by simp at h), hdZ.2 _ (fun c h => by simp at h)]
    rfl
  · rw [hdH.2 _ (fun a h => by simp at h), hdZ.1 c]
    rfl
  · rw [hdH.1 a]
    have hx : z1 ∘ (fun i => (.inl (.inl (.inr ((Fintype.equivFin Lw).symm i))) :
        ((Lz ⊕ Lw) ⊕ X) ⊕ (KI Lz Lw ⊕ Empty))) =
        ((y ∘ Sum.inl) ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm := by
      funext i
      simp only [Function.comp_apply]
      rw [hdZ.2 _ (fun c h => by simp at h)]
      rfl
    rw [hx]
    rfl
  · exact e.elim

lemma cost_decKI (X : Type) [Fintype X] [DecidableEq X] :
    ((decKI (Lz := Lz) (Lw := Lw) X).map Gate.cost).sum =
      (2 ^ Fintype.card Lz - 1) + (2 ^ Fintype.card Lw - 1) := by
  simp only [decKI, List.map_append, List.sum_append, Circ.cost_decoder]

lemma length_decKI_le (X : Type) [Fintype X] [DecidableEq X] :
    (decKI (Lz := Lz) (Lw := Lw) X).length ≤ 2 * 2 ^ Fintype.card Lz + 2 * 2 ^ Fintype.card Lw := by
  simp only [decKI, List.length_append, Circ.length_decoder]
  have a1 : 2 ^ (Fintype.card Lz + 1) - 1 ≤ 2 * 2 ^ Fintype.card Lz := by rw [pow_succ]; omega
  have a2 : 2 ^ (Fintype.card Lw + 1) - 1 ≤ 2 * 2 ^ Fintype.card Lw := by rw [pow_succ]; omega
  omega

/-- The words of a target read from the word inputs. -/
def wdsL (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool)
    (v : Bits (Lz ⊕ (Lw ⊕ Fin 2))) :
    List (Gate (FW h j ⊕ Fin bexp)) × List (Gate (FW h j ⊕ Fin bexp)) :=
  ((tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.vw,
    (tgt (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr ∘ Sum.inl))).1.ww)

/-- **Non-Clifford cost of one large-leaf invocation** with a split caller label of `lz + lw`
wires. -/
noncomputable def leafTcost (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeTcost h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K)
    (tCL bexp m K ah al lz) nb lz lw + 2 * (2 ^ lz + 2 ^ lw)

/-- **Width of one large-leaf invocation** (besides label, work, data and resources). -/
noncomputable def leafWcost (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeWcost h j (Prog.LW m) (Fin bexp) cs.length (wCL bexp m K ah al) nb lz lw +
    (2 ^ lz + 2 ^ lw)

/-- **Description size of one large-leaf invocation.** -/
noncomputable def leafScost (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) (nb ah al lz lw : ℕ) :
    ℝ :=
  gnodeScost h j (Prog.LW m) (Fin bexp) cs.length (Fin 2) (fun _ => wd ah al K)
    (sCL bexp m K ah al lz lw) nb lz lw + 4 * (2 ^ lz + 2 ^ lw)

variable (bexp m K cs eA nb ah al eAd)

/-- **The consumption circuit of the large leaf** (the `consume` field, in `LCons` form), for
a split caller label `Lz ⊕ Lw`: the indicators of the two parts and the two mode bits are
computed once per invocation, the node's child calls are fed large-leaf calls over the bilinear
table of the indicators. -/
@[irreducible] noncomputable def leafConsume (Lz Lw : Type) [Fintype Lz] [DecidableEq Lz] [Fintype Lw] [DecidableEq Lw]
    (tgt : Bits (Lz ⊕ Lw) → GProg h j (Fin bexp) (Bits (Fin K)) nb × Bool × Bool) :
    LCons (Lz ⊕ Lw) (XNG h j (Prog.LW m) (Fin bexp)) (Fin cs.length × (Fin 3 × Fin 2))
      (fun _ => wd ah al K)
      (fun x p => coeffL K eA ah al eAd (altsG (tgt x).1.kids (cs.get p.1) ∘ eA.symm) p.2.2)
      (fun x => execOp (gnodeSem cs (Micro.csemL bexp m K) (tgt x).1) (tgt x).2.1 (tgt x).2.2)
      (leafTcost bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw))
      (leafWcost bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw))
      (leafScost bexp m K h j cs nb ah al (Fintype.card Lz) (Fintype.card Lw)) := by
  -- the node over the label with indicators and mode wires
  have hcore := coreLevelG cs (Micro.csemL bexp m K)
    (fun q => Micro.csemL_mem_unitaryGroup q) eA (wc := fun _ : Fin 2 => wd ah al K)
    (coeffc := coeffL K eA ah al eAd) nb (LCI Lz Lw) (IZ := Lz) (IH := Lw ⊕ Fin 2)
    inpZL inpHL (Sum.inr 0) (Sum.inr 1) (kidsL bexp K nb tgt) (wdsL tgt)
    (fun v => ⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩)
    (fun t => callAtL bexp m K cs eA nb ah al eAd tgt t)
  -- the mode bits (split loads)
  have h1 := LCons.computedL (smloadI (fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
        ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XNG h j (Prog.LW m) (Fin bexp)))
      (fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) (modeL tgt))
    (fun g hg => smload_classical _ _ g hg)
    (fun v k => modeL tgt k (v ∘ Sum.inl))
    (fun z v => smload_persistent _ _ z v)
    (fun y => by
      rw [smloadI_clean]
      have e : (Sum.elim (y ∘ fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
          ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XNG h j (Prog.LW m) (Fin bexp)))
          (y ∘ fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) : Bits (Lz ⊕ Lw)) =
          (y ∘ Sum.inl) ∘ Sum.inl := by
        funext v; rcases v with v | v <;> rfl
      rw [e]) hcore
  -- the indicators (two separate decoders)
  have h2 := LCons.computedL (decKI (XNG h j (Prog.LW m) (Fin bexp)))
    (decKI_classical _) indL (fun z v => decKI_persistent _ z v)
    (fun y => decKI_clean _ y) h1
  have hl := length_smloadI_le (K := Fin 2)
    (P := ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XNG h j (Prog.LW m) (Fin bexp))
    (fun z : Lz => (Sum.inl (Sum.inl (Sum.inl z)) :
      ((Lz ⊕ Lw) ⊕ KI Lz Lw) ⊕ XNG h j (Prog.LW m) (Fin bexp)))
    (fun w : Lw => Sum.inl (Sum.inl (Sum.inr w))) (modeL tgt)
  have hl' := (Nat.cast_le (α := ℝ)).2 hl
  have hk := length_decKI_le (Lz := Lz) (Lw := Lw) (XNG h j (Prog.LW m) (Fin bexp))
  have hk' := (Nat.cast_le (α := ℝ)).2 hk
  simp only [Fintype.card_fin] at hl'
  push_cast at hl' hk'
  refine (h2.weaken ?_ ?_ ?_).congrM (fun x => ?_) |>.congrF ?_
  · -- non-Clifford count
    rw [cost_smloadI, cost_decKI]
    unfold leafTcost gnodeTcost
    have hn : 2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz ≤ 2 * (2 ^ Fintype.card Lw +
        2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      rw [Fintype.card_fin]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.sub_le _ 1)
        (Nat.sub_le _ 1))) _
    have hn' : ((2 * ((2 ^ Fintype.card Lw - 1) + (2 ^ Fintype.card Lz - 1)) +
        Fintype.card (Fin 2) * 2 ^ Fintype.card Lz : ℕ) : ℝ) ≤
        2 * (2 ^ Fintype.card Lw + 2 ^ Fintype.card Lz) + 2 * 2 ^ Fintype.card Lz := by
      exact_mod_cast hn
    have hd : ((2 ^ Fintype.card Lz - 1) + (2 ^ Fintype.card Lw - 1) : ℕ) ≤
        2 ^ Fintype.card Lz + 2 ^ Fintype.card Lw :=
      Nat.add_le_add (Nat.sub_le _ 1) (Nat.sub_le _ 1)
    have hd' : (((2 ^ Fintype.card Lz - 1) + (2 ^ Fintype.card Lw - 1) : ℕ) : ℝ) ≤
        2 ^ Fintype.card Lz + 2 ^ Fintype.card Lw := by
      exact_mod_cast hd
    rw [← sum_wc_tripleG]
    simp only [Fintype.card_sum, Fintype.card_fin] at hn' ⊢
    push_cast at hn' hd' ⊢
    linarith
  · -- width
    unfold leafWcost gnodeWcost
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_unit, Fintype.card_empty, KI]
    push_cast
    linarith
  · -- description size
    unfold leafScost gnodeScost
    rw [← sum_wc_tripleG]
    simp only [inpZL, inpHL, Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · -- the logical operator
    set v : Bits ((Lz ⊕ Lw) ⊕ KI Lz Lw) := Sum.elim x (indL x) with hv
    set y : Bits (LCI Lz Lw) := Sum.elim v (fun k => modeL tgt k (v ∘ Sum.inl)) with hy
    have hkids : kidsL bexp K nb tgt y = (tgt x).1.kids := by
      unfold kidsL
      rw [kidsB_oneHot ziL gL _ y ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm)
        ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm) (fun c => rfl) (fun a => rfl),
        labOf_oneHot]
    have hw : (Sum.elim ((Sum.elim (y ∘ inpZL) (y ∘ inpHL)) ∘ Sum.inl)
        ((Sum.elim (y ∘ inpZL) (y ∘ inpHL)) ∘ Sum.inr ∘ Sum.inl) : Bits (Lz ⊕ Lw)) = x := by
      funext v; rcases v with v | v <;> rfl
    have hp : gprogOf (kidsL bexp K nb tgt y) (wdsL tgt (Sum.elim (y ∘ inpZL) (y ∘ inpHL)))
        (⟨(tgt _).1.vw_le, (tgt _).1.ww_le⟩) = (tgt x).1 := by
      unfold gprogOf wdsL
      rw [hkids, hw]
    show execOp (gnodeSem cs (Micro.csemL bexp m K) (gprogOf _ _ _)) (y (inpHL (Sum.inr 0)))
      (y (inpHL (Sum.inr 1))) = _
    rw [hp]
    rfl
  · -- the coefficients
    funext x p
    set v : Bits ((Lz ⊕ Lw) ⊕ KI Lz Lw) := Sum.elim x (indL x) with hv
    set y : Bits (LCI Lz Lw) := Sum.elim v (fun k => modeL tgt k (v ∘ Sum.inl)) with hy
    have hkids : kidsL bexp K nb tgt y = (tgt x).1.kids := by
      unfold kidsL
      rw [kidsB_oneHot ziL gL _ y ((x ∘ Sum.inl) ∘ (Fintype.equivFin Lz).symm)
        ((x ∘ Sum.inr) ∘ (Fintype.equivFin Lw).symm) (fun c => rfl) (fun a => rfl),
        labOf_oneHot]
    show coeffL K eA ah al eAd (altsG (kidsL bexp K nb tgt y) (cs.get p.1) ∘ eA.symm) p.2.2 = _
    rw [hkids]

end Consume

/-! ### The large-leaf level -/

/-- **The large leaf as a recursion level**: graded node programs over microleaf program
strings, fed calls, events `Fin |cs| × (Fin 3 × Fin 2)` of width `wd ah al K`. -/
noncomputable def leafLevel (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al) : LevelImpl where
  W := WNode h j (Prog.LW m)
  Dw := DNode h j (Fin bexp)
  fW := inferInstance
  dW := inferInstance
  fD := inferInstance
  dD := inferInstance
  Prog := GProg h j (Fin bexp) (Bits (Fin K)) nb
  sem p := gnodeSem cs (Micro.csemL bexp m K) p
  sem_unitary p := gnodeSem_mem_unitaryGroup cs (fun q => Micro.csemL_mem_unitaryGroup q) p
  Ev := Fin cs.length × (Fin 3 × Fin 2)
  fE := inferInstance
  dE := inferInstance
  width _ := wd ah al K
  coeff p ev := coeffL K eA ah al eAd (altsG p.kids (cs.get ev.1) ∘ eA.symm) ev.2.2
  tcost lz lw := leafTcost bexp m K h j cs nb ah al lz lw
  wcost lz lw := leafWcost bexp m K h j cs nb ah al lz lw
  scost lz lw := leafScost bexp m K h j cs nb ah al lz lw
  consume Lz Lw _ _ _ _ tgt := leafConsume bexp m K cs eA nb ah al eAd Lz Lw tgt

/-- **The triple structure of the large-leaf level.** -/
noncomputable def leafLevel_triple (bexp m K h j : ℕ) (cs : List (Fin h → Bool)) {Mc : ℕ}
    (eA : AltG h j ≃ Fin Mc) (nb ah al : ℕ) (eAd : AdG h j ≃ Fin ah ⊕ Fin al) :
    (leafLevel bexp m K h j cs eA nb ah al eAd).Triple where
  T := cs.length * Fintype.card (Fin 2)
  equiv := evEquivG cs.length (Fin 2)
  tw _ := wd ah al K
  width_eq _ := rfl
  coeffT p t := coeffL K eA ah al eAd
    (altsG p.kids (cs.get ((encSEG cs.length (Fin 2)).symm t).1) ∘ eA.symm)
    ((encSEG cs.length (Fin 2)).symm t).2
  coeff_eq p e := submatrix_cast_eqG (fun _ : Fin cs.length × Fin 2 => wd ah al K)
    (fun q => coeffL K eA ah al eAd (altsG p.kids (cs.get q.1) ∘ eA.symm) q.2)
    (a := (e.1, e.2.2)) (b := (encSEG cs.length (Fin 2)).symm (evEquivG cs.length (Fin 2) e).1)
    (by rw [evEquivG_fst, Equiv.symm_apply_apply]) _

end LeafCall

end Graded

end
