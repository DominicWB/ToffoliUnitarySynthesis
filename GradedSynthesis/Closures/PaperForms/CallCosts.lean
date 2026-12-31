import GradedSynthesis.Closures.PaperForms.CallCircuits
import GradedSynthesis.Level.AsymUnroll

/-!
# The operations and the instruction bits of a call (Section 7.4)

The circuits of the recursion, split into their parts with `Splits`: the ordered widths of the phase
states, the calls, the operations apart from the binary linear maps, the output bits of these maps
and the qubits that they read, all for the same decomposition of the circuit.

* `opsApart P h L_r L_c L_i`: the operations of a call at height `h` apart from its linear maps,
  with the recursion of `On` but without the CNOT gates of the reads;
* `bitsRead P h L_c`: the instruction bits it reads and erases: the corrections of its phase
  states, the routing settings and the random bits of the two changes of basis, and those of all
  its smaller calls;
* `indicatorSum P L_r h L_i`: the qubits that the linear maps of a call read, summed over the call
  and all its smaller calls that are not leaf calls;
* `indicatorCount P L_r h L_i`: the indicators that a call computes with all its smaller calls;
* `splits_invC`, `splits_directInvC`, `isCall_leafC`: the call at height `h + 1`, the circuit of
  Lemma 7.1, and the leaf call;
* `IsConstructed.bounds`: the recursive circuit of the construction (`IsConstructed`) has the
  records, the resources and the list of widths of the recursion, every smaller call in it satisfies
  the contract on its records, and it computes `indicatorCount P L_r h L_i` indicators;
* `exists_calls`: every selection of programs at height `h` has such a circuit.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded.Paper.SingleProgram

open Level Level.Controls Prog Round Depth Supply Bank Colour ControlledPrograms

/-! ### The numbers -/

section Defs

variable {l : ℕ} (P : Plan l)

/-- The operations of preparing the phase states of a call at height `h + 1`, apart from the
linear maps: the decoders of the group and entry, the flags and copies, the routing networks, the
consumption of one phase state and the use of the correction bits. -/
def supplyOps (h Lc : ℕ) : ℕ :=
  2 * ((2 ^ (P.gI h + 1) - 1) + (2 ^ (P.kI h + 1) - 1)) +
    (Hn l h * 3 * (P.wid h + P.wid h) +
      2 * (6 * ((P.sp h).q * (P.sp h).q) +
        Hn l h * (P.wid h + P.wid h) * (3 * ((P.sp h).q * (P.sp h).q) + 2 * (P.sp h).q)) +
      (2 * (2 * (nEv (P.sp h).q (Hn l h) * P.wid h) +
          2 * (P.wid h * (2 * nEv (P.sp h).q (Hn l h) + 6 * ((P.sp h).rt.k * 2 ^ (P.sp h).rt.k) +
            3 * (P.sp h).Rb))) +
        (3 * ((P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h) +
          (2 * (2 ^ Lc * P.kr (h + 1)) + P.kr (h + 1)))))

/-- The operations of a change of basis apart from the reads of its random bits. -/
def basisOps (l h Lc : ℕ) : ℕ := 2 * (2 ^ Lc * rS l h) + 2 + 1366 * (l + 1) ^ 4

/-- The local operations of a call at height `h + 1` apart from the linear maps: those of one time
slot are multiplied by the number `s = 2^{hcL l h}` of slots. -/
noncomputable def localOps (h Lr Lc Li : ℕ) : ℕ :=
  2 * prepO P h Lr Li + supplyOps P h Lc + 3 * revT P h + 46 + 2 * basisOps l h Lc +
    2 ^ hcL l h * slotO l h

/-- The local instruction bits of a call at height `h + 1`, each read and erased with two linear
maps: the corrections of its phase state, the routing settings, and the random bits of the two
changes of basis. -/
noncomputable def localBits (h Lc : ℕ) : ℕ :=
  4 * (2 ^ Lc * P.kr (h + 1)) + 2 * BatchW.ancN (P.sp h).rt.k (P.sp h).Rb +
    8 * (2 ^ Lc * rS l h)

/-- **The operations of a call at height `h` apart from its binary linear maps.** -/
noncomputable def opsApart : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, Lc, _ => 2 * (18 * P.wid 0 + (2 * (2 ^ Lc * P.kr 0) + P.kr 0)) + 3 * leafKn l
  | h + 1, Lr, Lc, Li =>
      localOps P h Lr Lc Li + mulI l h * opsApart h Lr Lc (Lch P h Li)

/-- **The instruction bits read and erased by a call at height `h`** with all its smaller
calls. -/
noncomputable def bitsRead : ℕ → ℕ → ℕ
  | 0, Lc => 8 * (2 ^ Lc * P.kr 0)
  | h + 1, Lc => localBits P h Lc + mulI l h * bitsRead h Lc

/-- **The qubits that the linear maps of a call at height `h` read**, summed over the call and all
its smaller calls that are not leaf calls. A leaf call reads only the indicators that it is given
and the auxiliary qubit for its lookups, and all of these are counted in the call that makes it. -/
def indicatorSum (Lr : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, Li => mapInputs P h Lr Li + mulI l h * indicatorSum Lr h (Lch P h Li)

/-- **The number of indicators that a call at height `h` computes** with its decoders, padding
included, together with all its smaller calls. It is the number `A` of `IsConstructed`
(`IsConstructed.bounds`). -/
def indicatorCount (Lr : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h + 1, Li => (2 ^ Lch P h Li + 2 ^ Lr * 2 ^ Lch P h Li) +
      mulI l h * indicatorCount Lr h (Lch P h Li)

end Defs

/-! ### The building blocks -/

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I O : Set ι}
  {K : Circ ι → List ℕ → ℕ → ℕ → ℕ → Prop} {ws : List ℕ} {m n b a : ℕ}

lemma splits_chainX {α : Type} {c : α → Circ ι} (hc : ∀ i, Splits I O K (c i) ws m n b a) :
    ∀ s : List α, Splits I O K (chainX c s) (List.replicate s.length ws).flatten (s.length * m)
      (s.length * n) (s.length * b) (s.length * a)
  | [] => Splits.stop.mono rfl (by simp) (by simp) (by simp) (by simp)
  | i :: s => ((hc i).seq (splits_chainX hc s)).mono (by simp [List.replicate_succ])
      (by rw [List.length_cons]; ring) (le_of_eq (by rw [List.length_cons]; ring))
      (by rw [List.length_cons]; ring) (le_of_eq (by rw [List.length_cons]; ring))

lemma splits_modeC (md : Fin 2 → ι) (en : ι) {c : Circ ι} (hc : Splits I O K c ws m n b a) :
    Splits I O K (modeC md en c) ws m (n + 4) b a := by
  refine ((Splits.gates (enG md en)).seq (hc.seq (Splits.gates (enG md en)))).mono (by simp)
    (by omega) ?_ (by omega) (by omega)
  simp [enG]
  omega

variable {h j : ℕ} {CW CD : Type} [Fintype CW] [DecidableEq CW] [Rk CW] [Fintype CD]
  [DecidableEq CD]

lemma splits_nodeC (L : NodeLay h j CW CD ι) {core w₁ w₂ : Circ ι} {n₁ n₂ b₁ b₂ : ℕ}
    (hc : Splits I O K core ws m n b a) (h₁ : Splits I O K w₁ [] 0 n₁ b₁ 0)
    (h₂ : Splits I O K w₂ [] 0 n₂ b₂ 0) :
    Splits I O K (L.nodeC core w₁ w₂) ws m (42 + n₁ + n + n₂) (b₁ + b + b₂) a := by
  have e := opCount_nodeC L .stop .stop .stop
  simp only [NodeLay.nodeC, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount] at e
  unfold NodeLay.nodeC
  exact ((Splits.gates _).seq (h₁.seq ((Splits.gates _).seq (hc.seq
    ((Splits.gates _).seq (h₂.seq (Splits.gates _))))))).mono (by simp) (by omega) (by omega)
      (by omega) (by omega)

lemma splits_tsMember (q : NW h j CW CD → ι) (wa we : ι)
    (anc : Fin (h + Fintype.card (WN h j CW) + 2) → ι) (t₀ t₁ : Fin h → Bool) {c : Circ ι}
    (hc : Splits I O K c ws m n b a) :
    Splits I O K (tsMember q wa we anc t₀ t₁ c) ws m
      (n + 2 * (8 * (h + Fintype.card (WN h j CW)) + 14)) b a := by
  have e := opCount_tsMember_le q wa we anc t₀ t₁ .stop
  simp only [tsMember, Circ.opCount_seq, Circ.opCount_ofList, Circ.opCount] at e
  unfold tsMember
  exact ((Splits.gates _).seq (hc.seq (Splits.gates _))).mono (by simp) (by omega) (by omega)
    (by omega) (by omega)

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {Rc : Type} [Fintype Rc] [DecidableEq Rc]
  {Li : ℕ} {U : Bits (Rc ⊕ Fin Li) → Op (CW ⊕ CD)}

/-- One call of a colour: gates, the placed call and gates. -/
lemma splits_callDE (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    {I O : Set (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))}
    {K : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) → List ℕ → ℕ → ℕ → ℕ → Prop}
    (t : Fin h → Bool) (d : Fin 3) (hK : K (c.circ.map (CWg.callG ro ad d)) ws n b a) :
    Splits I O K (CWg.callDE ro ad c t d) ws 1
      (3 * (CWg.preC Ro h j CW CD c.Sc c.nb c.w t d).length + n +
        3 * (CWg.postC Ro h j CW CD c.Sc c.nb c.w t d).length) b a := by
  unfold CWg.callDE
  exact (((Splits.legalGates _).seq (.call hK)).seq (Splits.legalGates _)).mono (by simp)
    (by omega) (by omega) (by omega) (by omega)

/-- **One colour**: three calls and the gates around them. -/
lemma splits_colourSG (ro : Rc ↪ Ro ⊕ Fin 2) (ad : Fin Li ↪ LeafCall.AdG h j)
    (c : Call Rc Li (CW ⊕ CD) U)
    {I O : Set (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW))}
    {K : Circ (CWg Ro h j CW CD c.Sc c.nb c.w 23 (2 * h) (nWg h j CW)) → List ℕ → ℕ → ℕ → ℕ → Prop}
    (t t' : Fin h → Bool) (k : Ro ⊕ Fin 2)
    (hK : ∀ d, K (c.circ.map (CWg.callG ro ad d)) ws n b a) :
    Splits I O K (colourSG ro ad c t t' k) (ws ++ ws ++ ws) 3
      (2 * h + (3 * n + 3 * gatesC h j (nWg h j CW))) (3 * b) (3 * a) := by
  have hl := CWg.length_prepost_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) t
  have hn := CWg.length_shG_le (Ro := Ro) (j := j) (CW := CW) (CD := CD) (Sc := c.Sc)
    (nb := c.nb) (wr := c.w) k (gx t t')
  unfold colourSG colourGE
  exact ((Splits.gates _).seq ((((Splits.stop.seq (splits_callDE ro ad c t 0 (hK 0))).seq
    (splits_callDE ro ad c t 1 (hK 1))).seq (splits_callDE ro ad c t 2 (hK 2))).seq
      (Splits.gates _))).mono (by simp) (by omega) (by omega) (by omega) (by omega)

/-- One lookup of a leaf description, for a correction with at most `n` operations and `b` bits:
it consumes one phase state of the width of the lookup. -/
lemma splits_lookup {L ah al k : ℕ} (hk : 1 ≤ k) (W : XorLk.Wires ι L ah al k)
    (corr : Bits (Fin (LeafCall.wd ah al k + LeafCall.wd ah al k)) → List (Gate ι))
    (hc : ∀ s, CostApart I O (Circ.ofList (corr s)) n b) :
    Splits I O K (W.circ corr) [LeafCall.wd ah al k] 0 (18 * LeafCall.wd ah al k + n) b 0 := by
  have hh : 2 ^ ah ≤ LeafCall.wd ah al k := le_max_left _ _
  have hl : 2 ^ al * k ≤ LeafCall.wd ah al k := le_max_right _ _
  have hμ : 2 ^ al ≤ 2 ^ al * k := Nat.le_mul_of_pos_right _ hk
  have hk' : k ≤ 2 ^ al * k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos al)
  have e1 : 2 ^ (ah + 1) = 2 * 2 ^ ah := by rw [pow_succ]; ring
  have e2 : 2 ^ (al + 1) = 2 * 2 ^ al := by rw [pow_succ]; ring
  unfold XorLk.Wires.circ
  refine ((Splits.gates _).seq ((Splits.state (lt_of_lt_of_le (Nat.two_pow_pos ah) hh) _ _ _
    W.feedWires.hr W.feedWires.hro hc).seq (Splits.gates _))).mono (by simp) (by omega) ?_
      (by omega) (by omega)
  simp only [XorLk.Wires.pre, XorLk.Wires.post, List.length_append, List.length_reverse,
    XorLk.length_hReg, W.length_prepR]
  omega

/-- **The preparation of the bank**: the copies of the ports and the routing networks are ordinary
gates, and the routing settings are loaded by one linear map from the group indicators, with `N_a`
output bits. -/
lemma costApart_pre {H : ℕ} {w : Fin H → ℕ} {M R q hb Kb : ℕ} (τ : Fin hb ≃ TileIdx w q)
    (m : Fin M → Fin hb → Fin R × Fin R) (rt : Router R hb)
    {f : BatchW H w M R q hb Kb (BatchW.ancN rt.k R) → ι} (hf : Function.Injective f)
    (hI : ∀ g, f (.ind g) ∈ I) (hO : ∀ g, f (.anc g) ∈ O) :
    CostApart I O (Circ.ofList ((BatchW.pre τ m rt).map (Gate.map f)))
        (2 * (hb * q) + 2 * (q * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * R)))
        (BatchW.ancN rt.k R) ∧
      CostApart I O (Circ.ofList ((BatchW.pre τ m rt).reverse.map (Gate.map f)))
        (2 * (hb * q) + 2 * (q * (2 * hb + 6 * (rt.k * 2 ^ rt.k) + 3 * R)))
        (BatchW.ancN rt.k R) := by
  -- the copies into the tile ports
  have hcopy : ∀ g : Fin hb × Fin q → BatchW H w M R q hb Kb (BatchW.ancN rt.k R),
      (∀ p, (BatchW.ctrls τ m rt (g p)).length ≤ 1) →
      (Circ.xorInto ((Enum.list : List (Fin hb × Fin q)).map g) (BatchW.ctrls τ m rt)).length ≤
        hb * q := by
    intro g hg
    have hs : ∀ L : List (Fin hb × Fin q),
        (Circ.xorInto (L.map g) (BatchW.ctrls τ m rt)).length ≤ L.length := by
      intro L
      induction L with
      | nil => simp [Circ.xorInto]
      | cons p L ih =>
        have := hg p
        rw [List.map_cons, Circ.xorInto_cons, List.length_append, List.length_map, List.length_cons]
        omega
    refine (hs _).trans (le_of_eq ?_)
    rw [Enum.length_list, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hA := hcopy (fun p => .tA p.1 p.2) fun p => BatchW.length_ctrls_le τ m rt _
  have hB := hcopy (fun p => .tB p.1 p.2) fun p => BatchW.length_ctrls_le τ m rt _
  -- the settings
  have hS : ReadsBits (f ⁻¹' I) (f ⁻¹' O)
      (Circ.xorInto ((List.finRange (BatchW.ancN rt.k R)).map .anc)
        (BatchW.ctrls (K := Kb) τ m rt)) (BatchW.ancN rt.k R) :=
    readsBits_fanIn (x := .ind) (y := .anc)
      (fun g a => BatchW.ancSet m rt a ((BatchW.ancE rt.k R).symm g))
      (fun _ _ e => by simpa using e) (fun _ _ e => by simpa using e) (fun _ _ e => by simp at e)
      _ (fun _ => rfl) (BatchW.ctrls_ctrls τ m rt) hI hO
  have hr := Router.length_route (q := q) rt
  unfold BatchW.pre
  rw [Gen.Bank.loads_eq]
  constructor
  · simp only [List.map_append]
    refine ((((CostApart.gates _).append ((CostApart.gates _).append
      (CostApart.linear (hS.map hf (fun _ h => h) fun _ h => h)))).append
        (CostApart.gates _)).append (CostApart.gates _)).mono ?_ (by omega)
    simp only [List.length_map]
    omega
  · simp only [List.reverse_append, List.map_append]
    refine ((CostApart.gates _).append ((CostApart.gates _).append
      (((CostApart.linear (hS.reverse.map hf (fun _ h => h) fun _ h => h)).append
        (CostApart.gates _)).append (CostApart.gates _)))).mono ?_ (by omega)
    simp only [List.length_map, List.length_reverse]
    omega

lemma flatten_replicate_three (L : List ℕ) :
    ∀ s : ℕ, (List.replicate s (L ++ L ++ L)).flatten = (List.replicate (3 * s) L).flatten
  | 0 => rfl
  | s + 1 => by
    rw [show 3 * (s + 1) = 3 * s + 1 + 1 + 1 by omega]
    simp only [List.replicate_succ, List.flatten_cons, ← flatten_replicate_three L s,
      List.append_assoc]

end Blocks

/-! ### The calls -/

section Calls

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The placement of the smaller call** number `d` of the colour in time slot `i`. -/
noncomputable def placeCall (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    P.CW h Lr Lc (Lch P h Li) Scc → IW P h Lr Lc Li Scc :=
  chPl P h Lr Lc Li Scc i ∘ CWg.callG (n1 := 23) (n2 := 2 * hcL l h)
    (n3 := nWg (hcL l h) (jcL l h) (CWt l h)) (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (P.eIn h hh).toEmbedding d

lemma placeCall_injective (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    Function.Injective (placeCall P h Lr Lc Li Scc hh i d) :=
  (chPl_injective P h Lr Lc Li Scc i).comp (CWg.callG_injective _ _ _)

/-- The indicators given to a smaller call are those that the calling circuit computes. -/
lemma placeCall_iG (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3)
    (p : Bits (Fin Lr) × Bits (Fin (Lch P h Li))) :
    placeCall P h Lr Lc Li Scc hh i d (CallW.ro (RoC.iG p)) = gW' P h Lr Lc Li Scc p := rfl

/-- The auxiliary qubit given to a smaller call is one and the same qubit for all calls. -/
lemma placeCall_ax (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    placeCall P h Lr Lc Li Scc hh i d (CallW.ro RoC.ax) = cax P h Lr Lc Li Scc := rfl

/-- **The qubits that the linear maps of the changes of basis read**, the indicators of the full
label of the smaller calls and one auxiliary qubit, together with the auxiliary qubit that the
smaller calls use for their lookups. -/
noncomputable def basisInputs : Finset (IW P h Lr Lc Li Scc) :=
  insert (cax P h Lr Lc Li Scc) (insert (sax P h Lr Lc Li Scc)
    (Finset.univ.image (gW' P h Lr Lc Li Scc)))

/-- The indicators and the auxiliary qubit given to a smaller call are counted in `basisInputs`. -/
lemma placeCall_given (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    ∀ v ∈ givenIndicators P h Lr Lc (Lch P h Li) Scc, placeCall P h Lr Lc Li Scc hh i d v ∈
      (basisInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) := by
  rintro v (rfl | ⟨p, rfl⟩)
  · exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨p, Finset.mem_univ p, rfl⟩)))

/-- **The qubits that the linear maps of a call at height `h + 1` read**: besides those of the
changes of basis, the indicators that it is given, those of the groups, and the auxiliary qubit of
the corrections. -/
noncomputable def callInputs : Finset (IW P h Lr Lc Li Scc) :=
  (basisInputs P h Lr Lc Li Scc ∪ insert (CallW.ro RoC.ax)
    (Finset.univ.image fun p => CallW.ro (RoC.iG p))) ∪
      Finset.univ.image fun g => (ulay P h Lr Lc Li Scc).bk (.ind g)

lemma card_basisInputs_le :
    (basisInputs P h Lr Lc Li Scc).card ≤ 2 ^ Lr * 2 ^ Lch P h Li + 2 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)) 1)
  simp [Bits]

lemma card_callInputs_le : (callInputs P h Lr Lc Li Scc).card ≤ mapInputs P h Lr Li := by
  have h1 := card_basisInputs_le P h Lr Lc Li Scc
  have h2 : (insert (CallW.ro RoC.ax) (Finset.univ.image fun p => CallW.ro (RoC.iG p)) :
      Finset (IW P h Lr Lc Li Scc)).card ≤ 2 ^ Lr * 2 ^ Li + 1 := by
    refine (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
    simp [Bits]
  have h3 : (Finset.univ.image fun g => (ulay P h Lr Lc Li Scc).bk (.ind g)).card ≤
      (P.sp h).M := Finset.card_image_le.trans (by simp)
  have h4 := Finset.card_union_le (basisInputs P h Lr Lc Li Scc) (insert (CallW.ro RoC.ax)
    (Finset.univ.image fun p => CallW.ro (RoC.iG p)))
  refine (Finset.card_union_le _ _).trans ?_
  unfold mapInputs
  omega

lemma basisInputs_work : (basisInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) ⊆
    workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc) := by
  intro v hv
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hv) with rfl | hv
  · exact .inl ⟨_, rfl⟩
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact .inl ⟨_, rfl⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    exact .inl ⟨_, rfl⟩

lemma callInputs_work : (callInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) ⊆
    workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc) := by
  intro v hv
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hv) with hv | hv
  · rcases Finset.mem_union.1 hv with hv | hv
    · exact basisInputs_work P h Lr Lc Li Scc (Finset.mem_coe.2 hv)
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact .inr ⟨_, rfl⟩
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
        exact .inr ⟨_, rfl⟩
  · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hv
    exact .inl ⟨_, supPl_ind P h Lr Lc Li Scc g⟩

/-- The work qubits of a smaller call are work qubits of the calling circuit. -/
lemma placeCall_work (hh : h ≤ P.top) (i : Fin (2 ^ hcL l h)) (d : Fin 3) :
    ∀ v ∈ workQubits P h Lr Lc (Lch P h Li) Scc, placeCall P h Lr Lc Li Scc hh i d v ∈
      workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc) := by
  rintro v (⟨s, rfl⟩ | ⟨(((a | c | p) | (ck | k | u))), rfl⟩)
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

variable {I : Set (IW P h Lr Lc Li Scc)}
  {K : Circ (IW P h Lr Lc Li Scc) → List ℕ → ℕ → ℕ → ℕ → Prop} {ws : List ℕ} {n b a : ℕ}

/-- One time slot: three calls to its child circuit. -/
lemma splits_slotC {O : Set (IW P h Lr Lc Li Scc)} (hh : h ≤ P.top)
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h))
    (c : Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hR : P.CallRec hl (childDesc P hl h Lr Lc Li desc i) c (teleWeights (P.A h)))
    (hK : ∀ d, K (c.map (placeCall P h Lr Lc Li Scc hh i d)) ws n b a) :
    Splits I O K (slotC P hl h Lr Lc Li Scc hh desc i c hR) (ws ++ ws ++ ws) 3
      (2 * hcL l h + (3 * n + 3 * gatesC (hcL l h) (jcL l h)
        (nWg (hcL l h) (jcL l h) (CWt l h)))) (3 * b) (3 * a) := by
  unfold slotC
  refine (splits_colourSG (I := ∅) (O := ∅)
    (K := fun d vs n b a => K (d.map (chPl P h Lr Lc Li Scc i)) vs n b a) _ _
    (mkCallT P hl h Lr Lc Li Scc hh desc i c hR) _ _ _ fun d => ?_).map
      (chPl_injective P h Lr Lc Li Scc i) (fun _ h => h.elim) (fun _ h => h.elim)
        fun _ _ _ _ _ h => h
  have := hK d
  rw [placeCall, ← Circ.map_map] at this
  exact this

/-- **The product over the colours** makes `callCount l h` calls, one after the other. -/
lemma splits_coreI {O : Set (IW P h Lr Lc Li Scc)} (hh : h ≤ P.top)
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hK : ∀ i d, K ((cs i).map (placeCall P h Lr Lc Li Scc hh i d)) ws n b a) :
    Splits I O K (coreI P hl h Lr Lc Li Scc hh desc cs hcs)
      (List.replicate (callCount l h) ws).flatten (callCount l h)
      (2 ^ hcL l h * (3 * n + slotO l h)) (2 ^ hcL l h * (3 * b)) (2 ^ hcL l h * (3 * a)) := by
  unfold coreI
  have e : Fintype.card (WN (hcL l h) (jcL l h) (CWt l h)) = nWg (hcL l h) (jcL l h) (CWt l h) :=
    rfl
  have := splits_chainX (fun i => splits_tsMember (qI P h Lr Lc Li Scc)
    (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc) (tsW P h Lr Lc Li Scc) (colF l h i)
    (colF l h i.rev) (splits_slotC (I := I) (O := O) P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i)
      (hK i))) (List.finRange (2 ^ hcL l h))
  rw [List.length_finRange, flatten_replicate_three] at this
  refine this.mono rfl (Nat.mul_comm _ _) (Nat.mul_le_mul_left _ ?_) rfl le_rfl
  rw [e]
  unfold slotO
  omega

/-- A change of basis: its random bits are read and erased. -/
lemma splits_wordI (hI : ↑(basisInputs P h Lr Lc Li Scc) ⊆ I) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    Splits I (workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) K
      (wordI P hl h hk Lr Lc Li Scc desc i) [] 0 (basisOps l h Lc) (4 * (2 ^ Lc * rS l h)) 0 := by
  have h1 := opCount_wordI P hl h hk Lr Lc Li Scc desc i
  have h2 := Walsh.WG.length_fullW (uB l h) (bB l h) (tW l) (qW_ne_zero hl (Nat.lt_succ_of_le hk))
  have h3 := opW_tW_le hl h hk
  obtain ⟨hL, -⟩ := costApart_extRead (I := I)
    (O := workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) (readOK_ldI P h Lr Lc Li Scc)
    (fun p q e => by simpa [gW', CallW.sc] using e)
    (fun p => hI (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))))))
    (hI (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    (fun q => .inl ⟨_, rfl⟩) (sdT P hl h Lr Lc Li desc i)
  rw [wordI_eq]
  unfold WordLay.wordG ldI
  refine .part ((((hL.append (CostApart.gates _)).append (CostApart.gates _)).append
    (CostApart.gates _)).append hL |>.mono ?_ (by omega))
  simp only [List.length_map, List.length_singleton]
  unfold basisOps
  omega

/-- The preparation of the phase states of a call, with the reversal for the adjoint: it consumes
one phase state of width `P.wid (h + 1)`. -/
lemma splits_supI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Splits (callInputs P h Lr Lc Li Scc) (workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) K
      (supI P hl h Lr Lc Li Scc desc) [P.wid (h + 1)] 0 (supplyOps P h Lc + 3 * revT P h)
      (4 * (2 ^ Lc * P.kr (h + 1)) + 2 * BatchW.ancN (P.sp h).rt.k (P.sp h).Rb) 0 := by
  set L := ulay P h Lr Lc Li Scc
  have hR := opCount_revI P h Lr Lc Li Scc
  rw [Circ.opCount_ofList] at hR
  have hd := L.length_dec (P.sp h).encG (P.sp h).enc
  have hY := L.W.length_hY
  have hF := L.W.length_fwd
  obtain ⟨hp₁, hp₂⟩ := costApart_pre (Kb := 0)
    (I := (callInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)))
    (O := workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc))
    (oneTile (nEv (P.sp h).q (Hn l h)) (P.wid h) (P.wid_pos h)) (P.sp h).m' (P.sp h).rt
    L.bk_injective
    (fun g => Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ g))))
    (fun g => .inl ⟨_, rfl⟩)
  have hg : ∀ p, (CallW.ro (RoC.iG p) : IW P h Lr Lc Li Scc) ∈
      (callInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) := fun p =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨p, Finset.mem_univ p, rfl⟩))))
  have ha : (CallW.ro RoC.ax : IW P h Lr Lc Li Scc) ∈
      (callInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) :=
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_insert_self _ _)))
  have hw' : ∀ q, wdI P h Lr Lc Li Scc q ∈ workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc) :=
    fun q => .inr ⟨_, rfl⟩
  have hc : ∀ s, CostApart (callInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc))
      (workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc))
      (Circ.ofList (corrI P hl h Lr Lc Li Scc desc s))
      (2 * (2 ^ Lc * P.kr (h + 1)) + P.kr (h + 1)) (4 * (2 ^ Lc * P.kr (h + 1))) := fun s =>
    costApart_wordCorr (readOK_I P h Lr Lc Li Scc)
      (fun p q e => by simpa [CallW.ro, RoC.iG] using e) hg ha hw'
      (QI P hl h Lr Lc Li desc) _ s
  have W := L.feedWires
  unfold supI USup.pSupG USup.pCoreG Wires.circ packedFeed
  refine (((Splits.gates _).seq ((((Splits.gates _).seq ((Splits.gates _).seq
    (((Splits.part hp₁).seq ((Splits.state (P.wid_pos (h + 1)) _ _ _ W.hr W.hro hc).seq
      (.part hp₂))).seq (Splits.gates _)))).seq (Splits.gates _)))).seq (Splits.gates _)).mono
        (by simp) (by omega) ?_ (by omega) (by omega)
  simp only [List.length_reverse]
  rw [hd, hY, hF, hR]
  unfold supplyOps
  have hw : P.wid (h + 1) + P.wid (h + 1) =
    (P.sp h).Rb * P.wid h + (P.sp h).Rb * P.wid h := rfl
  omega

/-- **A call at height `h + 1`**: one phase state of width `P.wid (h + 1)`, then `callCount l h`
calls to its child circuits. -/
theorem splits_invC (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hK : ∀ i d, K ((cs i).map (placeCall P h Lr Lc Li Scc hh i d)) (childWidthList P h) n b a) :
    Splits (callInputs P h Lr Lc Li Scc) (workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) K
      (invC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
        (wordI P hl h hk Lr Lc Li Scc desc 1)) (childWidthList P (h + 1)) (callCount l h)
      (localOps P h Lr Lc Li + mulI l h * n) (localBits P h Lc + mulI l h * b) (mulI l h * a) := by
  have p₁ := opCount_prepI P h Lr Lc Li Scc
  rw [Circ.opCount_ofList] at p₁
  have hI : (basisInputs P h Lr Lc Li Scc : Set (IW P h Lr Lc Li Scc)) ⊆
      callInputs P h Lr Lc Li Scc := fun v hv =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.1 hv)))
  unfold invC bodyI
  refine (splits_modeC _ _ ((Splits.gates _).seq
    ((splits_supI P hl h Lr Lc Li Scc desc).seq
    ((splits_nodeC _ (splits_coreI P hl h Lr Lc Li Scc hh desc cs hcs hK)
      (splits_wordI P hl h Lr Lc Li Scc hI hk desc 0)
      (splits_wordI P hl h Lr Lc Li Scc hI hk desc 1)).seq (Splits.gates _))))).mono ?_ (by omega)
        ?_ ?_ ?_
  · simp [childWidthList]
  · rw [List.length_reverse, p₁, localOps, mulI]
    have e : 2 ^ hcL l h * (3 * n + slotO l h) =
      3 * 2 ^ hcL l h * n + 2 ^ hcL l h * slotO l h := by ring
    omega
  · rw [localBits, mulI]
    have e : 2 ^ hcL l h * (3 * b) = 3 * 2 ^ hcL l h * b := by ring
    omega
  · rw [mulI]
    exact le_of_eq (by ring)

/-- **The circuit of Lemma 7.1**, whose own phase states are given: it consumes the list
`widthList P h`, makes `callCount l h` calls to its child circuits, and its linear maps read the
random bits of the two changes of basis only. -/
theorem splits_directInvC (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hK : ∀ i d, K ((cs i).map (placeCall P h Lr Lc Li Scc hh i d)) (childWidthList P h) n b a) :
    Splits (basisInputs P h Lr Lc Li Scc) (workQubits P (h + 1) Lr Lc Li (ScN P h Lr Lc Li Scc)) K
      (directInvC P hl h Lr Lc Li Scc hh desc cs hcs (wordI P hl h hk Lr Lc Li Scc desc 0)
        (wordI P hl h hk Lr Lc Li Scc desc 1)) (widthList P h) (callCount l h)
      (localOps P h Lr Lc Li + mulI l h * n) (8 * (2 ^ Lc * rS l h) + mulI l h * b)
      (mulI l h * a) := by
  have p₁ := opCount_prepI P h Lr Lc Li Scc
  have hR := opCount_revI P h Lr Lc Li Scc
  rw [Circ.opCount_ofList] at p₁ hR
  unfold directInvC directBodyI revG_I
  refine (splits_modeC _ _ ((Splits.gates _).seq ((Splits.gates _).seq
    ((splits_nodeC _ (splits_coreI P hl h Lr Lc Li Scc hh desc cs hcs hK)
      (splits_wordI P hl h Lr Lc Li Scc subset_rfl hk desc 0)
      (splits_wordI P hl h Lr Lc Li Scc subset_rfl hk desc 1)).seq (Splits.gates _))))).mono ?_
        (by omega) ?_ ?_ ?_
  · simp [widthList]
  · rw [List.length_reverse, p₁, hR, localOps, mulI]
    have e : 2 ^ hcL l h * (3 * n + slotO l h) =
      3 * 2 ^ hcL l h * n + 2 ^ hcL l h * slotO l h := by ring
    omega
  · rw [mulI]
    have e : 2 ^ hcL l h * (3 * b) = 3 * 2 ^ hcL l h * b := by ring
    omega
  · rw [mulI]
    exact le_of_eq (by ring)

/-- The list of widths of the circuit of Lemma 7.1, and its `callCount l h` calls, each of them to
one of the circuits `cs i`. -/
theorem consumes_directInvC (hh : h ≤ P.top) (hk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))) :
    Consumes (Placed cs (childWidthList P h)) (directInvC P hl h Lr Lc Li Scc hh desc cs hcs
      (wordI P hl h hk Lr Lc Li Scc desc 0) (wordI P hl h hk Lr Lc Li Scc desc 1))
      (widthList P h) (callCount l h) :=
  (splits_directInvC (K := fun d vs _ _ _ => Placed cs (childWidthList P h) d vs) (n := 0) (b := 0)
    (a := 0) P hl h Lr Lc Li Scc hh hk desc cs hcs fun i d =>
      ⟨rfl, i, _, placeCall_injective P h Lr Lc Li Scc hh i d, rfl⟩).consumes fun _ _ _ _ _ h => h

omit [Fintype Scc] [DecidableEq Scc] [Rk Scc] in
/-- **A leaf call** consumes two phase states of width `w_k`, one to load the description of the
leaf matrix and one to erase it. Its linear maps read only the indicators that it is given and the
auxiliary qubit that it is given for its lookups (`givenIndicators`). -/
theorem isCall_leafC (desc : P.DescF (F := F) 0 Lr Lc Li) :
    IsCall P hl 0 desc (P.leafC desc) (opsApart P 0 Lr Lc Li) (bitsRead P 0 Lc) 0 := by
  refine ⟨P.callRec_leafC hl desc, ?_⟩
  have hI : (Micro.leafCirc (Micro.decP7 (bexp l) (gridExp l) (KL l))).opCount ≤ 3 * leafKn l :=
    (Micro.counts_leafCircB (bexp l) (gridExp l) (KL l)).2.1
  obtain ⟨gs, hgs⟩ : ∃ gs, Micro.leafCirc (Micro.decP7 (bexp l) (gridExp l) (KL l)) =
      Circ.ofList gs := ⟨_, by unfold Micro.leafCirc; rw [Circ.legal_ofList, Circ.map_ofList]⟩
  rw [hgs, Circ.opCount_ofList] at hI
  have hc : ∀ (b : Bool) s, CostApart {v | v = Lf.axW ∨ ∃ p, v = Lf.iGW p} {v | ∃ q, v = Lf.wdW q}
      (Circ.ofList (Lf.corr (bexp := bexp l) (m := gridExp l) desc b s))
      (2 * (2 ^ Lc * P.kr 0) + P.kr 0) (4 * (2 ^ Lc * P.kr 0)) := fun b s =>
    costApart_wordCorr (I := {v | v = Lf.axW ∨ ∃ p, v = Lf.iGW p}) (O := {v | ∃ q, v = Lf.wdW q})
      Lf.readOK (fun p q e => by simpa [Lf.iGW, SelLeaf.cW] using e)
      (fun p => Or.inr ⟨p, rfl⟩) (Or.inl rfl) (fun q => ⟨q, rfl⟩) (Lf.lkQr desc) _ s
  unfold Plan.leafC
  rw [Lf.circ_eq]
  unfold SelLeaf.call SelLeaf.cI
  rw [hgs, Circ.map_ofList]
  refine (((splits_lookup (K := fun _ _ _ _ _ => False) (one_le_KL l) _ _ (hc false)).seq
    ((Splits.gates _).seq (splits_lookup (one_le_KL l) _ _ (hc true)))).map Lf.place_injective
      ?_ ?_ fun _ _ _ _ _ h => h).mono ?_ (by omega) ?_ ?_ (by omega)
  · rintro v (rfl | ⟨p, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, rfl⟩
  · rintro v ⟨q, rfl⟩
    exact .inr ⟨.inr (.inl q), rfl⟩
  · rfl
  · have hw : LeafCall.wd P.ah P.al (KL l) = P.wid 0 := rfl
    rw [hw, opsApart, List.length_map]
    omega
  · rw [bitsRead]
    omega

end Calls

/-! ### Calls at every height -/

end Graded.Paper.SingleProgram

namespace Graded.Paper.ControlledPrograms

open Level Level.Controls Prog Round Depth Supply Bank Colour SingleProgram

/-- **The bounds hold for the recursive circuit of the construction.** Every circuit with
`IsConstructed` has no `T` gates, satisfies the Toffoli and operation bounds of the cost recursion,
and has the decomposition `IsCall` with all its smaller calls: the ordered list of widths, the
contract of every call, the operations apart from the binary linear maps, the instruction bits and
the qubits that the maps read, with the totals `opsApart`, `bitsRead` and `indicatorSum`. The number
of indicators that it computes, with all its smaller calls, is `indicatorCount`. -/
theorem IsConstructed.bounds {l : ℕ} {P : Plan l} {hl : 4095 ≤ l} : ∀ {h Lr Lc Li : ℕ}
    {desc : P.DescF (F := walshFam l) h Lr Lc Li} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    {c : Circ (P.CW h Lr Lc Li Sc)} {A : ℕ}, IsConstructed P hl h desc c A →
      c.NoT ∧ c.tofCount ≤ Tn P h Lr Lc Li ∧ c.opCount ≤ On P h Lr Lc Li ∧
        IsCall P hl h desc c (opsApart P h Lr Lc Li) (bitsRead P h Lc) (indicatorSum P Lr h Li) ∧
          A = indicatorCount P Lr h Li := by
  intro h Lr Lc Li desc Sc _ _ c A hc
  induction hc with
  | leaf desc => exact ⟨P.noT_leafC desc, tofCount_leafC_le_Tn P desc, opCount_leafC_le_On P desc,
      isCall_leafC P hl _ _ _ desc, rfl⟩
  | @call h Lr Lc Li Scc i1 i2 i3 hh hk desc cs A hR hc ih =>
    refine ⟨invNoT hl P h hk hh Lr Lc Li Scc desc cs hR fun i => (ih i).1,
      tofCount_invC_le_Tn P hl h Lr Lc Li Scc hh hk desc cs hR fun i => (ih i).2.1,
      opCount_invC_le_On P hl h Lr Lc Li Scc hh hk desc cs hR fun i => (ih i).2.2.1,
      isCall_succ.2 ⟨callRec_invC P hl h Lr Lc Li Scc hh hk desc cs hR,
        callInputs P h Lr Lc Li Scc, _, card_callInputs_le P h Lr Lc Li Scc,
        callInputs_work P h Lr Lc Li Scc,
        Nat.add_le_add_right (card_callInputs_le P h Lr Lc Li Scc) _,
        splits_invC P hl h Lr Lc Li Scc hh hk desc cs hR fun i d =>
          ⟨rfl, i, Scc, i1, i2, cs i, _, placeCall_injective P h Lr Lc Li Scc hh i d,
            fun v hv => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_coe.1 (placeCall_given P h Lr Lc Li Scc hh i d v hv)))),
            placeCall_work P h Lr Lc Li Scc hh i d, rfl, (ih i).2.2.2.1⟩⟩, ?_⟩
    rw [card_callIndicators, Finset.sum_congr rfl fun i _ => congrArg (3 * ·) (ih i).2.2.2.2,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, indicatorCount, mulI]
    ring

/-- The contract on the records, for the recursive circuit of the construction. -/
theorem IsConstructed.callRec {l : ℕ} {P : Plan l} {hl : 4095 ≤ l} {h Lr Lc Li : ℕ}
    {desc : P.DescF (F := walshFam l) h Lr Lc Li} {Sc : Type} [Fintype Sc] [DecidableEq Sc]
    {c : Circ (P.CW h Lr Lc Li Sc)} {A : ℕ} (hc : IsConstructed P hl h desc c A) :
    P.CallRec hl desc c (teleWeights (P.A h)) := hc.bounds.2.2.2.1.callRec

/-- **The indicators of the circuit of Lemma 7.1**, computed by its own decoder and by those of all
its smaller calls. -/
theorem isConstructedTop_intro {l : ℕ} {P : Plan l} {hl : 4095 ≤ l} {h Lr Lc Li : ℕ}
    {desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li} {Scc : Type} [Fintype Scc]
    [DecidableEq Scc] [Rk Scc] (hh : h ≤ P.top) (hk : h ≤ kk l)
    {cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc)}
    (hR : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    (hc : ∀ i, IsConstructed P hl h (childDesc P hl h Lr Lc Li desc i) (cs i)
      (indicatorCount P Lr h (Lch P h Li))) :
    IsConstructedTop P hl h desc (fun i => (cs i).legal)
      (directInvC P hl h Lr Lc Li Scc hh desc cs hR (wordI P hl h hk Lr Lc Li Scc desc 0)
        (wordI P hl h hk Lr Lc Li Scc desc 1)).legal (indicatorCount P Lr (h + 1) Li) := by
  refine ⟨hh, hk, cs, _, hR, hc, fun _ => rfl, rfl, ?_⟩
  rw [card_callIndicators, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    indicatorCount, mulI]
  ring

end Graded.Paper.ControlledPrograms

namespace Graded.Paper.SingleProgram

open Level Level.Controls Prog Round Depth Supply Bank Colour ControlledPrograms

/-- **Every selection of programs at height `h` has a call circuit with the list of the
recursion.** For labels of any lengths there is a scratch register, giving at most
`Wn P h Lr Lc Li` qubits, on which every selection has a circuit without `T` gates with the
records of a call, the Toffoli and operation bounds of the cost recursion, and the decomposition
`IsCall` with all its smaller calls: the ordered list of widths, the contract of every call, the
operations apart from the binary linear maps, the instruction bits and the qubits that the maps
read, with the totals `opsApart`, `bitsRead` and `indicatorSum`. The circuit is the recursive
circuit of the construction itself (`IsConstructed`), which computes `indicatorCount P Lr h Li`
indicators, and all these bounds are proved for it (`IsConstructed.bounds`). -/
theorem exists_calls {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (htop : kk l ≤ P.top) :
    ∀ h, h ≤ kk l + 1 → ∀ Lr Lc Li : ℕ,
    ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc),
      Fintype.card (P.CW h Lr Lc Li Sc) ≤ Wn P h Lr Lc Li ∧
      ∀ desc : P.DescF (F := walshFam l) h Lr Lc Li, ∃ c : Circ (P.CW h Lr Lc Li Sc),
        c.NoT ∧ P.CallRec hl desc c (teleWeights (P.A h)) ∧ c.tofCount ≤ Tn P h Lr Lc Li ∧
          c.opCount ≤ On P h Lr Lc Li ∧
          IsCall P hl h desc c (opsApart P h Lr Lc Li) (bitsRead P h Lc) (indicatorSum P Lr h Li) ∧
          IsConstructed P hl h desc c (indicatorCount P Lr h Li) := by
  suffices H : ∀ h, h ≤ kk l + 1 → ∀ Lr Lc Li : ℕ,
      ∃ (Sc : Type) (_ : Fintype Sc) (_ : DecidableEq Sc),
        Fintype.card (P.CW h Lr Lc Li Sc) ≤ Wn P h Lr Lc Li ∧
        ∀ desc : P.DescF (F := walshFam l) h Lr Lc Li, ∃ (c : Circ (P.CW h Lr Lc Li Sc)) (A : ℕ),
          IsConstructed P hl h desc c A by
    intro h hh Lr Lc Li
    obtain ⟨Sc, i1, i2, hcard, hSc⟩ := H h hh Lr Lc Li
    refine ⟨Sc, i1, i2, hcard, fun desc => ?_⟩
    obtain ⟨c, A, hc⟩ := hSc desc
    obtain ⟨h1, h2, h3, h4, rfl⟩ := hc.bounds
    exact ⟨c, h1, h4.callRec, h2, h3, h4, hc⟩
  intro h
  induction h with
  | zero => exact fun _ Lr Lc Li => ⟨P.LfSc, inferInstance, inferInstance,
      (card_leafCW_eq_Wn P Lr Lc Li).le, fun desc => ⟨P.leafC desc, 0, .leaf desc⟩⟩
  | succ h ih =>
    intro hle Lr Lc Li
    have hk : h ≤ kk l := by omega
    obtain ⟨Scc, i1, i2, hcard, hScc⟩ := ih (by omega) Lr Lc (Lch P h Li)
    letI : Rk Scc := Rk.ofEquiv (Fintype.equivFin Scc)
    refine ⟨ScN P h Lr Lc Li Scc, inferInstance, inferInstance,
      card_CW_succ_le_Wn P h Lr Lc Li Scc hcard, fun desc => ?_⟩
    choose cs A hcs using fun i => hScc (childDesc P hl h Lr Lc Li desc i)
    exact ⟨_, _, .call (hk.trans htop) hk desc cs A (fun i => (hcs i).callRec) hcs⟩

end Graded.Paper.SingleProgram
