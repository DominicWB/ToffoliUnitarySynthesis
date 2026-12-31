import GradedSynthesis.Bank.Route
import GradedSynthesis.Bank.Tiling
import GradedSynthesis.Bank.Graph
import GradedSynthesis.Programs.Grid
import GradedSynthesis.Semantics.SelTeleport

/-!
# One bank for an entire sequential template (Section 6.4), logical form

A template has `H` events with widths `w e`; alternative `a : Fin M` has coefficient matrices
`F a e ∈ 𝔽₂^{w_e × w_e}`. With tile size `q`, every event splits into `⌈w_e/q⌉²` tiles
(`Bank.tileMat`); the `h` tiles of the template are enumerated by `τ : Fin h ≃ TileIdx w q`.
A bank `m : Fin M → Fin h → Fin R × Fin R` (`IsBank m`: one induced matching per alternative,
edge-disjoint) places tile `t` of alternative `a` at the bipartite edge `m a t`.

The dense matrix `F̂ ∈ 𝔽₂^{Rq × Rq}` (`Fhat`) puts tile `t` of alternative `a` in block `m a t`
(well defined by edge-disjointness, `Fhat0_block`). The preparation `pre` is

1. `loads`: CNOT copies of the event-port bits into the tile ports (padding stays `0`), and CNOT
   parity loads, from the one-hot indicators, of the routing settings (switches and link enables)
   of the left list `(m a ·).1` and of the right list `(m a ·).2` (`ancSet`);
2. the coherent scatter of Lemma 6.2 (the routing circuit of `Bank/Route.lean`) of the left tile
   ports into the left bank;
3. the same scatter of the right tile ports into the right bank.

The shared ancillas (`anc`, `ancN k R` of them, numbered by `ancE`) hold the intermediate wires of
the routing (restored to zero by each scatter) and the two blocks of settings.

**Main theorems.** `bank_event`: for every `E` supported on basis states with clean scratch and
one-hot indicators (`Good`),
`listOp pre.reverse * listOp (czReg F̂ bankL bankR) * listOp pre * E
  = mono id (fun z => sgn (selPhase F z)) * E`,
`selPhase F z = Σ_a [ind_a] Σ_e zbil (F a e) (z ∘ portA e) (z ∘ portB e)`. `bank_event_sel`
(for `M ≠ 0`) states the right-hand side with `F (sel z) e`, and `bank_event_map` transports the
identity along an injective wire map into a larger circuit. Proof: on branch `a` only the
endpoints of the induced matching of `a` are occupied, so the fixed dense layer supplies exactly
the tile phases of `a` (`bank_phase`), whose sum is the template phase by exact tiling
(`zbil_tiles`). Moreover `listOp pre.reverse * listOp pre = 1` (`pre_reverse_mul`), and the
Toffoli count of `pre` is `2 q (2 k 2^k + 3R) ≤ 4 q · ancN k R` (`cost_pre`, `cost_pre_le`).
No axiom is used. (The index registers `iL`, `iR` of `K` bits are not used by the routing and
stay clean.)
-/

open Matrix

namespace Graded

/-! ### CNOT fan-in layers -/

namespace Circ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- CNOTs from the wires `cs v` into each target `v ∈ vs`. -/
def xorInto (vs : List ι) (cs : ι → List ι) : List (Gate ι) :=
  vs.flatMap fun v => (cs v).map fun c => Gate.cnot c v

omit [Fintype ι] [DecidableEq ι] in
lemma xorInto_classical (vs : List ι) (cs : ι → List ι) : ∀ g ∈ xorInto vs cs, Classical g := by
  intro g hg
  simp only [xorInto, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  trivial

omit [Fintype ι] [DecidableEq ι] in
lemma xorInto_cons (v : ι) (vs : List ι) (cs : ι → List ι) :
    xorInto (v :: vs) cs = (cs v).map (fun c => Gate.cnot c v) ++ xorInto vs cs := by
  simp [xorInto]

/-- Semantics of a fan-in layer whose controls are never targets. -/
lemma listFn_xorInto (cs : ι → List ι) (hcs : ∀ v, ∀ c ∈ cs v, cs c = []) :
    ∀ (vs : List ι), vs.Nodup → ∀ (z : Bits ι) (u : ι),
      listFn (xorInto vs cs) z u = if u ∈ vs then xor (z u) (xorList z (cs u)) else z u := by
  intro vs
  induction vs with
  | nil => intro _ z u; simp [xorInto]
  | cons v vs ih =>
    intro hnd z u
    have hv : v ∉ vs := (List.nodup_cons.1 hnd).1
    have hcv : ∀ c ∈ cs v, c ≠ v := by
      intro c hc hcv
      subst hcv
      have h0 := hcs c c hc
      rw [h0] at hc
      simp at hc
    rw [xorInto_cons, listFn_append, Function.comp_apply, listFn_cnots_into _ v hcv,
      ih (List.nodup_cons.1 hnd).2]
    set z' := Function.update z v (xor (z v) (xorList z (cs v))) with hz'
    by_cases huv : u = v
    · subst huv
      rw [if_neg hv, if_pos List.mem_cons_self, hz', Function.update_self]
    · have hz'u : z' u = z u := Function.update_of_ne huv _ _
      by_cases hu : u ∈ vs
      · rw [if_pos hu, if_pos (List.mem_cons_of_mem _ hu), hz'u]
        congr 1
        apply xorList_congr
        intro c hc
        by_cases hcv' : c = v
        · have h0 : cs c = [] := hcs u c hc
          rw [hz', hcv', Function.update_self]
          rw [hcv'] at h0
          rw [h0]
          simp [xorList]
        · exact Function.update_of_ne hcv' _ _
      · rw [if_neg hu, if_neg (by simp [huv, hu]), hz'u]

omit [Fintype ι] [DecidableEq ι] in
/-- One-hot indicators indexed by `Fin M`: the XOR of a set of indicators is membership. -/
lemma xorList_onehot_fin {M : ℕ} (ind : Fin M → ι) (z : Bits ι) (a : Fin M)
    (hz : ∀ a', z (ind a') = decide (a' = a)) :
    ∀ l : List (Fin M), l.Nodup → xorList z (l.map ind) = decide (a ∈ l)
  | [], _ => rfl
  | b :: l, hnd => by
    have h1 : xorList z (ind b :: l.map ind) = xor (z (ind b)) (xorList z (l.map ind)) := rfl
    rw [List.map_cons, h1, xorList_onehot_fin ind z a hz l (List.nodup_cons.1 hnd).2, hz b]
    by_cases hb : b = a
    · subst hb
      have : b ∉ l := (List.nodup_cons.1 hnd).1
      simp [this]
    · simp [hb, Ne.symm hb]

end Circ

namespace Bank

open Circ

/-! ### Tiles and wires -/

/-- Tiles of a template with widths `w` and tile size `q`: `(event, row block, column block)`. -/
abbrev TileIdx {H : ℕ} (w : Fin H → ℕ) (q : ℕ) : Type :=
  Σ e : Fin H, Fin (nblk (w e) q) × Fin (nblk (w e) q)

/-- Wires of a bank event: event output ports, one-hot alternative indicators, and scratch
(tile row/column ports, left/right endpoint index registers, left/right banks, program
ancillas shared by both scatters). -/
inductive BatchW (H : ℕ) (w : Fin H → ℕ) (M R q h K ng : ℕ)
  | portA : (e : Fin H) → Fin (w e) → BatchW H w M R q h K ng
  | portB : (e : Fin H) → Fin (w e) → BatchW H w M R q h K ng
  | ind : Fin M → BatchW H w M R q h K ng
  | tA : Fin h → Fin q → BatchW H w M R q h K ng
  | tB : Fin h → Fin q → BatchW H w M R q h K ng
  | iL : Fin h → Fin K → BatchW H w M R q h K ng
  | iR : Fin h → Fin K → BatchW H w M R q h K ng
  | bL : Fin R → Fin q → BatchW H w M R q h K ng
  | bR : Fin R → Fin q → BatchW H w M R q h K ng
  | anc : Fin ng → BatchW H w M R q h K ng
  deriving DecidableEq, Fintype

namespace BatchW

variable {H : ℕ} {w : Fin H → ℕ} {M R q h K ng : ℕ}

/-- The wires of a bank event as a sum of explicit finite types, constructor by constructor. -/
def proxyE : BatchW H w M R q h K ng ≃
    (Σ e : Fin H, Fin (w e)) ⊕ ((Σ e : Fin H, Fin (w e)) ⊕ (Fin M ⊕ ((Fin h × Fin q) ⊕
      ((Fin h × Fin q) ⊕ ((Fin h × Fin K) ⊕ ((Fin h × Fin K) ⊕ ((Fin R × Fin q) ⊕
        ((Fin R × Fin q) ⊕ Fin ng)))))))) where
  toFun
    | portA e i => .inl ⟨e, i⟩
    | portB e i => .inr (.inl ⟨e, i⟩)
    | ind a => .inr (.inr (.inl a))
    | tA t i => .inr (.inr (.inr (.inl (t, i))))
    | tB t i => .inr (.inr (.inr (.inr (.inl (t, i)))))
    | iL t k => .inr (.inr (.inr (.inr (.inr (.inl (t, k))))))
    | iR t k => .inr (.inr (.inr (.inr (.inr (.inr (.inl (t, k)))))))
    | bL r i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, i))))))))
    | bR r i => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, i)))))))))
    | anc g => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr g))))))))
  invFun
    | .inl ⟨e, i⟩ => portA e i
    | .inr (.inl ⟨e, i⟩) => portB e i
    | .inr (.inr (.inl a)) => ind a
    | .inr (.inr (.inr (.inl (t, i)))) => tA t i
    | .inr (.inr (.inr (.inr (.inl (t, i))))) => tB t i
    | .inr (.inr (.inr (.inr (.inr (.inl (t, k)))))) => iL t k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (t, k))))))) => iR t k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, i)))))))) => bL r i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, i))))))))) => bR r i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr g)))))))) => anc g
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨e, i⟩ | ⟨e, i⟩ | a | ⟨t, i⟩ | ⟨t, i⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨r, i⟩ | ⟨r, i⟩ | g <;>
      rfl

/-- **The wires of a bank event in an explicit order**: the constructors in order, each in the
order of its arguments. -/
instance instEnum : Enum (BatchW H w M R q h K ng) :=
  Enum.ofEquiv proxyE

/-- Clean scratch: tile ports, index registers, banks and program ancillas are `0`. -/
def Clean (z : Bits (BatchW H w M R q h K ng)) : Prop :=
  (∀ t i, z (tA t i) = false) ∧ (∀ t i, z (tB t i) = false) ∧ (∀ t k, z (iL t k) = false) ∧
    (∀ t k, z (iR t k) = false) ∧ (∀ r i, z (bL r i) = false) ∧ (∀ r i, z (bR r i) = false) ∧
    ∀ g, z (anc g) = false

/-- The indicators are one-hot at the alternative `a`. -/
def OneHot (z : Bits (BatchW H w M R q h K ng)) (a : Fin M) : Prop :=
  ∀ a', z (ind a') = decide (a' = a)

/-- The selected alternative: an alternative whose indicator is set (`0` if there is none). -/
noncomputable def sel [NeZero M] (z : Bits (BatchW H w M R q h K ng)) : Fin M :=
  if hz : ∃ a, z (ind a) = true then hz.choose else 0

lemma sel_eq [NeZero M] {z : Bits (BatchW H w M R q h K ng)} {a : Fin M} (ha : OneHot z a) :
    sel z = a := by
  have hex : ∃ a', z (ind a') = true := ⟨a, by rw [ha a]; simp⟩
  rw [sel, dif_pos hex]
  have := hex.choose_spec
  rw [ha] at this
  simpa using this

/-- Roles of the shared ancillas: the intermediate wires of the routing, then the switch
settings and link enables of the left and of the right scatter. -/
abbrev AncRole (k R : ℕ) : Type :=
  (Fin k → Bool) ⊕ ((SwI k ⊕ Fin R × Fin 3) ⊕ (SwI k ⊕ Fin R × Fin 3))

/-- Number of shared ancillas. -/
def ancN (k R : ℕ) : ℕ := 2 ^ k + 2 * (k * 2 ^ k + 3 * R)

lemma card_AncRole (k R : ℕ) : Fintype.card (AncRole k R) = ancN k R := by
  simp only [AncRole, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_SwI, Fintype.card_prod, ancN]
  ring

/-- The shared ancillas, numbered. -/
def ancE (k R : ℕ) : AncRole k R ≃ Fin (ancN k R) :=
  Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (card_AncRole k R))

/-- Wire map of the left scatter: left bank, tile row ports, intermediate wires, left settings. -/
noncomputable def fL (k : ℕ) : RtW R h q k → BatchW H w M R q h K (ancN k R)
  | .bank r b => bL r b
  | .src j b => tA j b
  | .mid p => anc (ancE k R (Sum.inl p))
  | .sw s => anc (ancE k R (Sum.inr (Sum.inl (Sum.inl s))))
  | .en r l => anc (ancE k R (Sum.inr (Sum.inl (Sum.inr (r, l)))))

/-- Wire map of the right scatter: right bank, tile column ports, intermediate wires, right
settings. -/
noncomputable def fR (k : ℕ) : RtW R h q k → BatchW H w M R q h K (ancN k R)
  | .bank r b => bR r b
  | .src j b => tB j b
  | .mid p => anc (ancE k R (Sum.inl p))
  | .sw s => anc (ancE k R (Sum.inr (Sum.inr (Sum.inl s))))
  | .en r l => anc (ancE k R (Sum.inr (Sum.inr (Sum.inr (r, l)))))

lemma fL_injective (k : ℕ) :
    Function.Injective (fL (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K) k) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [fL]

lemma fR_injective (k : ℕ) :
    Function.Injective (fR (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K) k) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [fR]

/-- The left bank as a register of `R q` wires (word-major). -/
def bankL : Fin (R * q) → BatchW H w M R q h K ng :=
  fun p => bL (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- The right bank as a register of `R q` wires (word-major). -/
def bankR : Fin (R * q) → BatchW H w M R q h K ng :=
  fun p => bR (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-! ### The gate list -/

section Pre

variable (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)

/-- The event-port bit copied into the tile row port `(t, i)` (none for padding). -/
def srcA (t : Fin h) (i : Fin q) : List (BatchW H w M R q h K ng) :=
  if hI : ((τ t).2.1 : ℕ) * q + i < w (τ t).1 then [portA (τ t).1 ⟨_, hI⟩] else []

/-- The event-port bit copied into the tile column port `(t, j)` (none for padding). -/
def srcB (t : Fin h) (j : Fin q) : List (BatchW H w M R q h K ng) :=
  if hJ : ((τ t).2.2 : ℕ) * q + j < w (τ t).1 then [portB (τ t).1 ⟨_, hJ⟩] else []

/-- The left destination list of alternative `a`. -/
def lstL (a : Fin M) : Fin h → Fin R := fun t => (m a t).1

/-- The right destination list of alternative `a`. -/
def lstR (a : Fin M) : Fin h → Fin R := fun t => (m a t).2

variable (rt : Router R h)

/-- **The routing tests of a bank** (routing of Lemma 6.2): the drawn graph has the tested property
(`Router.Asg`, found by bipartite matching) for both lists of every alternative. A graph is used
only after these tests have passed. -/
def Tests : Prop := ∀ a : Fin M, rt.Asg (lstL m a) ∧ rt.Asg (lstR m a)

/-- A graph with Hall's condition up to `h` passes the tests of every bank. -/
lemma tests_of_hall (hm : IsBank m) (hn : HallTo h rt.nbr) : Tests m rt :=
  fun a => ⟨rt.asg_of_hall hn _ (hm.left_inj a), rt.asg_of_hall hn _ (hm.right_inj a)⟩

/-- The value of a shared ancilla after the loads on branch `a`: zero on the intermediate wires,
the routing settings of the left and the right list elsewhere. -/
noncomputable def ancSet (a : Fin M) : AncRole rt.k R → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl (Sum.inl s)) => rt.swSet (lstL m a) s
  | Sum.inr (Sum.inl (Sum.inr p)) => rt.enSet (lstL m a) p.1 p.2
  | Sum.inr (Sum.inr (Sum.inl s)) => rt.swSet (lstR m a) s
  | Sum.inr (Sum.inr (Sum.inr p)) => rt.enSet (lstR m a) p.1 p.2

/-- Indicators of the alternatives whose setting at the shared ancilla `g` is on. -/
noncomputable def srcAnc (g : Fin (ancN rt.k R)) : List (BatchW H w M R q h K (ancN rt.k R)) :=
  ((List.finRange M).filter fun a => ancSet m rt a ((ancE rt.k R).symm g)).map ind

/-- Controls of the CNOT layer: event ports for tile ports, indicators for the settings. -/
noncomputable def ctrls :
    BatchW H w M R q h K (ancN rt.k R) → List (BatchW H w M R q h K (ancN rt.k R))
  | portA _ _ => []
  | portB _ _ => []
  | ind _ => []
  | tA t i => srcA τ t i
  | tB t j => srcB τ t j
  | iL _ _ => []
  | iR _ _ => []
  | bL _ _ => []
  | bR _ _ => []
  | anc g => srcAnc m rt g

/-- Copies of the event ports into the tile ports and parity loads of the routing settings
(CNOT gates only). -/
noncomputable def loads : List (Gate (BatchW H w M R q h K (ancN rt.k R))) :=
  xorInto Enum.elems (ctrls τ m rt)

/-- The preparation: copies and loads, left scatter, right scatter (Lemma 6.2). -/
noncomputable def pre : List (Gate (BatchW H w M R q h K (ancN rt.k R))) :=
  loads τ m rt ++ (rt.route (q := q)).map (Gate.map (fL rt.k)) ++
    (rt.route (q := q)).map (Gate.map (fR rt.k))

end Pre

/-! ### The dense bank matrix -/

section Fhat

variable (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R)
  (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))

/-- Tile `t` of alternative `a`. -/
def tileOf (a : Fin M) (t : Fin h) : Matrix (Fin q) (Fin q) (ZMod 2) :=
  tileMat q (F a (τ t).1) (τ t).2.1 (τ t).2.2

/-- The dense bank matrix, indexed by (bank word, bit): tile `t` of alternative `a` is placed in
block `m a t`. -/
def Fhat0 : Matrix (Fin R × Fin q) (Fin R × Fin q) (ZMod 2) :=
  fun p p' => ∑ a, ∑ t, if m a t = (p.1, p'.1) then tileOf τ F a t p.2 p'.2 else 0

/-- The dense bank matrix `F̂` on the flattened bank registers `bankL`, `bankR`. -/
def Fhat : Matrix (Fin (R * q)) (Fin (R * q)) (ZMod 2) :=
  fun p p' => Fhat0 τ m F (finProdFinEquiv.symm p) (finProdFinEquiv.symm p')

/-- The selected template phase `Σ_a [ind_a] Σ_e a_eᵀ F_{a,e} b_e`. -/
def selPhase (z : Bits (BatchW H w M R q h K ng)) : ZMod 2 :=
  ∑ a, bv (z (ind a)) * ∑ e, zbil (F a e) (z ∘ portA e) (z ∘ portB e)

lemma selPhase_of_oneHot {z : Bits (BatchW H w M R q h K ng)} {a : Fin M} (ha : OneHot z a) :
    selPhase F z = ∑ e, zbil (F a e) (z ∘ portA e) (z ∘ portB e) := by
  unfold selPhase
  rw [Finset.sum_eq_single a]
  · rw [ha a]; simp
  · intro a' _ ha'
    rw [ha a', decide_eq_false ha']
    simp
  · simp

/-- Entries of `F̂` at a cross pair of endpoints of one alternative: the matching is induced and
the alternatives are edge-disjoint, so only the diagonal tiles survive. -/
lemma Fhat0_cross (hm : IsBank m) (a : Fin M) (t t' : Fin h) (i j : Fin q) :
    Fhat0 τ m F ((m a t).1, i) ((m a t').2, j) = if t = t' then tileOf τ F a t i j else 0 := by
  unfold Fhat0
  have key : ∀ a' t'', m a' t'' = ((m a t).1, (m a t').2) ↔ (t = t' ∧ a' = a ∧ t'' = t) := by
    intro a' t''
    constructor
    · intro he
      by_cases htt : t = t'
      · subst htt
        have h1 : m a' t'' = m a t := by rw [he]
        have ha' : a' = a := hm.disjoint a' t'' a t h1
        subst ha'
        exact ⟨rfl, rfl, hm.left_inj a' (congrArg Prod.fst h1)⟩
      · exact absurd he (hm.induced a t t' a' t'' htt)
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [key]
  by_cases htt : t = t'
  · subst htt
    rw [if_pos rfl]
    rw [Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero
      (fun t'' _ => if_neg (fun h' => ha' h'.2.1))) (fun h' => absurd (Finset.mem_univ _) h')]
    rw [Finset.sum_eq_single t (fun t'' _ ht'' => if_neg (fun h' => ht'' h'.2.2))
      (fun h' => absurd (Finset.mem_univ _) h')]
    rw [if_pos ⟨rfl, rfl, rfl⟩]
  · rw [if_neg htt]
    apply Finset.sum_eq_zero
    intro a' _
    apply Finset.sum_eq_zero
    intro t'' _
    exact if_neg (fun h' => htt h'.1)

/-- `F̂` holds tile `t` of alternative `a` in block `m a t`. -/
lemma Fhat0_block (hm : IsBank m) (a : Fin M) (t : Fin h) (i j : Fin q) :
    Fhat0 τ m F ((m a t).1, i) ((m a t).2, j) = tileOf τ F a t i j := by
  rw [Fhat0_cross τ m F hm a t t i j, if_pos rfl]

/-- Blocks that are not edges of any alternative are zero. -/
lemma Fhat0_off (r r' : Fin R) (hr : ∀ a t, m a t ≠ (r, r')) (i j : Fin q) :
    Fhat0 τ m F (r, i) (r', j) = 0 := by
  unfold Fhat0
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro t _
  exact if_neg (hr a t)

lemma sum_comm4 {α β γ δ N : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid N] (f : α → β → γ → δ → N) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
        apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        exact Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
        apply Finset.sum_congr rfl; intro c _; exact Finset.sum_comm

lemma sum_prod_ite_fst {α β N : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [AddCommMonoid N] (x : α) (G : α × β → N) :
    ∑ p : α × β, (if x = p.1 then G p else 0) = ∑ i, G (x, i) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (Ne.symm hb)]
  · simp

/-- **Bank phase.** If on branch `a` the left bank holds `Σ_t [left endpoint of t = r] α_t` and
the right bank `Σ_t [right endpoint of t = r] β_t`, the dense layer contributes exactly the sum of
the tile phases of `a`. -/
lemma bank_phase (hm : IsBank m) (a : Fin M) (L Rb : Fin R × Fin q → ZMod 2)
    (α β : Fin h → Fin q → ZMod 2)
    (hL : ∀ p, L p = ∑ t, if (m a t).1 = p.1 then α t p.2 else 0)
    (hR : ∀ p, Rb p = ∑ t, if (m a t).2 = p.1 then β t p.2 else 0) :
    ∑ p, ∑ p', Fhat0 τ m F p p' * L p * Rb p' =
      ∑ t, ∑ i, ∑ j, tileOf τ F a t i j * α t i * β t j := by
  have e1 : ∀ p p', Fhat0 τ m F p p' * L p * Rb p' =
      ∑ t, ∑ t', if (m a t).1 = p.1 then (if (m a t').2 = p'.1 then
        Fhat0 τ m F p p' * α t p.2 * β t' p'.2 else 0) else 0 := by
    intro p p'
    rw [hL, hR, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t' _
    split_ifs <;> ring
  simp only [e1]
  rw [sum_comm4]
  apply Finset.sum_congr rfl
  intro t _
  have e2 : ∀ t' : Fin h, ∑ p : Fin R × Fin q, ∑ p' : Fin R × Fin q,
      (if (m a t).1 = p.1 then (if (m a t').2 = p'.1 then
        Fhat0 τ m F p p' * α t p.2 * β t' p'.2 else 0) else 0) =
      ∑ i, ∑ j, (if t = t' then tileOf τ F a t i j else 0) * α t i * β t' j := by
    intro t'
    have hirr : ∀ p : Fin R × Fin q, ∑ p' : Fin R × Fin q,
        (if (m a t).1 = p.1 then (if (m a t').2 = p'.1 then
          Fhat0 τ m F p p' * α t p.2 * β t' p'.2 else 0) else 0) =
        if (m a t).1 = p.1 then ∑ p' : Fin R × Fin q, (if (m a t').2 = p'.1 then
          Fhat0 τ m F p p' * α t p.2 * β t' p'.2 else 0) else 0 := by
      intro p
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [hirr]
    rw [sum_prod_ite_fst]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_prod_ite_fst]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fhat0_cross τ m F hm a t t' i j]
  simp only [e2]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (Ne.symm ht')]
    ring
  · simp

end Fhat

/-! ### The basis map of the preparation -/

section Semantics

variable (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)

/-- Good inputs of a bank event: clean scratch and one-hot indicators. -/
def Good (z : Bits (BatchW H w M R q h K ng)) : Prop := Clean z ∧ ∃ a, OneHot z a

lemma ctrls_ctrls (v : BatchW H w M R q h K (ancN rt.k R)) :
    ∀ c ∈ ctrls τ m rt v, ctrls τ m rt c = [] := by
  intro c hc
  cases v with
  | portA e i => simp [ctrls] at hc
  | portB e i => simp [ctrls] at hc
  | ind a => simp [ctrls] at hc
  | tA t i =>
    simp only [ctrls, srcA] at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      rfl
    · simp at hc
  | tB t j =>
    simp only [ctrls, srcB] at hc
    split_ifs at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      rfl
    · simp at hc
  | iL t k => simp [ctrls] at hc
  | iR t k => simp [ctrls] at hc
  | bL r i => simp [ctrls] at hc
  | bR r i => simp [ctrls] at hc
  | anc g =>
    simp only [ctrls, srcAnc, List.mem_map] at hc
    obtain ⟨a, _, rfl⟩ := hc
    rfl

lemma listFn_loads (z : Bits (BatchW H w M R q h K (ancN rt.k R)))
    (u : BatchW H w M R q h K (ancN rt.k R)) :
    listFn (loads τ m rt) z u = xor (z u) (xorList z (ctrls τ m rt u)) := by
  rw [loads, listFn_xorInto _ (ctrls_ctrls τ m rt) _ Enum.nodup_elems,
    if_pos (Enum.mem_elems u)]

lemma loads_of_ctrls_nil (z : Bits (BatchW H w M R q h K (ancN rt.k R)))
    (u : BatchW H w M R q h K (ancN rt.k R))
    (hu : ctrls τ m rt u = []) : listFn (loads τ m rt) z u = z u := by
  rw [listFn_loads, hu]
  simp [xorList]

lemma loads_tA {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Clean z) (t : Fin h)
    (i : Fin q) :
    listFn (loads τ m rt) z (tA t i) = blockBits q (z ∘ portA (τ t).1) (τ t).2.1 i := by
  rw [listFn_loads, hz.1 t i]
  simp only [ctrls, srcA, blockBits]
  split_ifs <;> simp [xorList]

lemma loads_tB {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Clean z) (t : Fin h)
    (j : Fin q) :
    listFn (loads τ m rt) z (tB t j) = blockBits q (z ∘ portB (τ t).1) (τ t).2.2 j := by
  rw [listFn_loads, hz.2.1 t j]
  simp only [ctrls, srcB, blockBits]
  split_ifs <;> simp [xorList]

/-- The shared ancillas after the loads hold the settings of branch `a`. -/
lemma loads_anc {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Clean z) {a : Fin M}
    (ha : OneHot z a) (x : AncRole rt.k R) :
    listFn (loads τ m rt) z (anc (ancE rt.k R x)) = ancSet m rt a x := by
  rw [listFn_loads, hz.2.2.2.2.2.2 _]
  simp only [ctrls, srcAnc, Equiv.symm_apply_apply]
  rw [xorList_onehot_fin ind z a ha _ ((List.nodup_finRange M).filter _)]
  simp [List.mem_filter]

/-- Basis map of the left scatter. -/
noncomputable def rtLFn (z : Bits (BatchW H w M R q h K (ancN rt.k R))) :
    Bits (BatchW H w M R q h K (ancN rt.k R)) :=
  Function.extend (fL rt.k) (rt.routeFn (z ∘ fL rt.k)) z

/-- Basis map of the right scatter. -/
noncomputable def rtRFn (z : Bits (BatchW H w M R q h K (ancN rt.k R))) :
    Bits (BatchW H w M R q h K (ancN rt.k R)) :=
  Function.extend (fR rt.k) (rt.routeFn (z ∘ fR rt.k)) z

omit τ m in
lemma rtLFn_of_ne (z : Bits (BatchW H w M R q h K (ancN rt.k R)))
    (v : BatchW H w M R q h K (ancN rt.k R)) (hv : ∀ r b, bL r b ≠ v) : rtLFn rt z v = z v := by
  by_cases hex : ∃ x, fL rt.k x = v
  · obtain ⟨x, rfl⟩ := hex
    rw [rtLFn, (fL_injective rt.k).extend_apply]
    cases x with
    | bank r b => exact absurd rfl (hv r b)
    | src j b => rfl
    | mid p => rfl
    | sw s => rfl
    | en r l => rfl
  · rw [rtLFn, Function.extend_apply' _ _ _ hex]

omit τ m in
lemma rtRFn_of_ne (z : Bits (BatchW H w M R q h K (ancN rt.k R)))
    (v : BatchW H w M R q h K (ancN rt.k R)) (hv : ∀ r b, bR r b ≠ v) : rtRFn rt z v = z v := by
  by_cases hex : ∃ x, fR rt.k x = v
  · obtain ⟨x, rfl⟩ := hex
    rw [rtRFn, (fR_injective rt.k).extend_apply]
    cases x with
    | bank r b => exact absurd rfl (hv r b)
    | src j b => rfl
    | mid p => rfl
    | sw s => rfl
    | en r l => rfl
  · rw [rtRFn, Function.extend_apply' _ _ _ hex]

omit τ m in
lemma rtLFn_bL (z : Bits (BatchW H w M R q h K (ancN rt.k R))) (r : Fin R) (i : Fin q) :
    rtLFn rt z (bL r i) = rt.routeFn (z ∘ fL rt.k) (RtW.bank r i) := by
  rw [show (bL r i : BatchW H w M R q h K (ancN rt.k R)) = fL rt.k (RtW.bank r i) from rfl, rtLFn,
    (fL_injective rt.k).extend_apply]

omit τ m in
lemma rtRFn_bR (z : Bits (BatchW H w M R q h K (ancN rt.k R))) (r : Fin R) (j : Fin q) :
    rtRFn rt z (bR r j) = rt.routeFn (z ∘ fR rt.k) (RtW.bank r j) := by
  rw [show (bR r j : BatchW H w M R q h K (ancN rt.k R)) = fR rt.k (RtW.bank r j) from rfl, rtRFn,
    (fR_injective rt.k).extend_apply]

lemma clean_loads {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Good z) :
    rt.Clean (listFn (loads τ m rt) z ∘ fL rt.k) := by
  obtain ⟨hc, a, ha⟩ := hz
  intro p
  show listFn (loads τ m rt) z (anc (ancE rt.k R (Sum.inl p))) = false
  rw [loads_anc τ m rt hc ha]
  rfl

lemma clean_rtL {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Good z) :
    rt.Clean (rtLFn rt (listFn (loads τ m rt) z) ∘ fR rt.k) := by
  obtain ⟨hc, a, ha⟩ := hz
  intro p
  show rtLFn rt (listFn (loads τ m rt) z) (anc (ancE rt.k R (Sum.inl p))) = false
  rw [rtLFn_of_ne rt _ _ (fun r b => by simp), loads_anc τ m rt hc ha]
  rfl

/-- The preparation acts on good inputs as copies and loads, then the two scatters. -/
theorem actsAs_pre :
    ActsAs (pre (K := K) τ m rt) Good (fun z => rtRFn rt (rtLFn rt (listFn (loads τ m rt) z))) := by
  have h1 : ActsAs (loads τ m rt) (Good (H := H) (w := w) (M := M) (R := R) (q := q) (h := h)
      (K := K) (ng := ancN rt.k R)) (listFn (loads τ m rt)) :=
    ActsAs.of_classical (xorInto_classical _ _) (fun _ _ => rfl)
  have h2 := ActsAs.map (fL_injective (H := H) (w := w) (M := M) (K := K) rt.k)
    (rt.actsAs_route (q := q))
  have h3 := ActsAs.map (fR_injective (H := H) (w := w) (M := M) (K := K) rt.k)
    (rt.actsAs_route (q := q))
  exact ((h1.append h2 (fun z hz => clean_loads τ m rt hz)).append h3
    (fun z hz => clean_rtL τ m rt hz)).congr (fun _ hz => hz) (fun _ _ => rfl)

lemma pre_isInvol : ∀ g ∈ pre (K := K) τ m rt, g.isInvol = true := by
  intro g hg
  simp only [pre, List.mem_append, List.mem_map] at hg
  rcases hg with (hg | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩
  · exact Gate.isInvol_of_classical (xorInto_classical _ _ g hg)
  · rw [Gate.isInvol_map]
    exact Gate.isInvol_of_classical (rt.route_classical g' hg')
  · rw [Gate.isInvol_map]
    exact Gate.isInvol_of_classical (rt.route_classical g' hg')

/-- The preparation is undone by its reverse (all its gates are self-inverse). -/
theorem pre_reverse_mul :
    listOp (pre (K := K) τ m rt).reverse * listOp (pre (K := K) τ m rt) = 1 :=
  listOp_reverse_mul_self _ (pre_isInvol τ m rt)

/-- Contents of the left bank after the preparation, on branch `a` (Lemma 6.2 with the settings of
the left list). -/
lemma final_bL (hm : IsBank m) (hrt : Tests m rt) {z : Bits (BatchW H w M R q h K (ancN rt.k R))}
    (hz : Clean z)
    {a : Fin M} (ha : OneHot z a) (r : Fin R) (i : Fin q) :
    bv (rtRFn rt (rtLFn rt (listFn (loads τ m rt) z)) (bL r i)) =
      ∑ t, if (m a t).1 = r then bv (blockBits q (z ∘ portA (τ t).1) (τ t).2.1 i) else 0 := by
  have hsw : ∀ s, (listFn (loads τ m rt) z ∘ fL rt.k) (RtW.sw s) = rt.swSet (lstL m a) s := by
    intro s
    show listFn (loads τ m rt) z (anc (ancE rt.k R (Sum.inr (Sum.inl (Sum.inl s))))) = _
    rw [loads_anc τ m rt hz ha]
    rfl
  have hen : ∀ r' l, (listFn (loads τ m rt) z ∘ fL rt.k) (RtW.en r' l) =
      rt.enSet (lstL m a) r' l := by
    intro r' l
    show listFn (loads τ m rt) z (anc (ancE rt.k R (Sum.inr (Sum.inl (Sum.inr (r', l)))))) = _
    rw [loads_anc τ m rt hz ha]
    rfl
  rw [rtRFn_of_ne rt _ _ (fun r' b => by simp), rtLFn_bL,
    rt.routeFn_bank_of_set _ (lstL m a) (hm.left_inj a) (hrt a).1 hsw hen]
  have hb : (listFn (loads τ m rt) z ∘ fL rt.k) (RtW.bank r i) = false := by
    show listFn (loads τ m rt) z (bL r i) = false
    rw [loads_of_ctrls_nil τ m rt z _ rfl]
    exact hz.2.2.2.2.1 r i
  rw [hb, bv_false, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  have hs : (listFn (loads τ m rt) z ∘ fL rt.k) (RtW.src t i) =
      blockBits q (z ∘ portA (τ t).1) (τ t).2.1 i := by
    show listFn (loads τ m rt) z (tA t i) = _
    rw [loads_tA τ m rt hz t i]
  rw [hs]
  rfl

/-- Contents of the right bank after the preparation, on branch `a`. -/
lemma final_bR (hm : IsBank m) (hrt : Tests m rt) {z : Bits (BatchW H w M R q h K (ancN rt.k R))}
    (hz : Clean z)
    {a : Fin M} (ha : OneHot z a) (r : Fin R) (j : Fin q) :
    bv (rtRFn rt (rtLFn rt (listFn (loads τ m rt) z)) (bR r j)) =
      ∑ t, if (m a t).2 = r then bv (blockBits q (z ∘ portB (τ t).1) (τ t).2.2 j) else 0 := by
  have hsw : ∀ s, (rtLFn rt (listFn (loads τ m rt) z) ∘ fR rt.k) (RtW.sw s) =
      rt.swSet (lstR m a) s := by
    intro s
    show rtLFn rt (listFn (loads τ m rt) z) (anc (ancE rt.k R (Sum.inr (Sum.inr (Sum.inl s))))) = _
    rw [rtLFn_of_ne rt _ _ (fun r b => by simp), loads_anc τ m rt hz ha]
    rfl
  have hen : ∀ r' l, (rtLFn rt (listFn (loads τ m rt) z) ∘ fR rt.k) (RtW.en r' l) =
      rt.enSet (lstR m a) r' l := by
    intro r' l
    show rtLFn rt (listFn (loads τ m rt) z)
      (anc (ancE rt.k R (Sum.inr (Sum.inr (Sum.inr (r', l)))))) = _
    rw [rtLFn_of_ne rt _ _ (fun r b => by simp), loads_anc τ m rt hz ha]
    rfl
  rw [rtRFn_bR, rt.routeFn_bank_of_set _ (lstR m a) (hm.right_inj a) (hrt a).2 hsw hen]
  have hb : (rtLFn rt (listFn (loads τ m rt) z) ∘ fR rt.k) (RtW.bank r j) = false := by
    show rtLFn rt (listFn (loads τ m rt) z) (bR r j) = false
    rw [rtLFn_of_ne rt _ _ (fun r' b => by simp), loads_of_ctrls_nil τ m rt z _ rfl]
    exact hz.2.2.2.2.2.1 r j
  rw [hb, bv_false, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  have hs : (rtLFn rt (listFn (loads τ m rt) z) ∘ fR rt.k) (RtW.src t j) =
      blockBits q (z ∘ portB (τ t).1) (τ t).2.2 j := by
    show rtLFn rt (listFn (loads τ m rt) z) (tB t j) = _
    rw [rtLFn_of_ne rt _ _ (fun r' b => by simp), loads_tB τ m rt hz t j]
  rw [hs]
  rfl

variable (F : Fin M → (e : Fin H) → Matrix (Fin (w e)) (Fin (w e)) (ZMod 2))

/-- **The phase on branch `a`**: the dense layer on the prepared banks gives the template phase
of alternative `a`. -/
theorem phase_final (hm : IsBank m) (hrt : Tests m rt) (hq : 0 < q)
    {z : Bits (BatchW H w M R q h K (ancN rt.k R))} (hz : Clean z) {a : Fin M} (ha : OneHot z a) :
    zbil (Fhat τ m F) (rtRFn rt (rtLFn rt (listFn (loads τ m rt) z)) ∘ bankL)
        (rtRFn rt (rtLFn rt (listFn (loads τ m rt) z)) ∘ bankR) =
      ∑ e, zbil (F a e) (z ∘ portA e) (z ∘ portB e) := by
  set zf := rtRFn rt (rtLFn rt (listFn (loads τ m rt) z)) with hzf
  have hre : zbil (Fhat τ m F) (zf ∘ bankL) (zf ∘ bankR) =
      ∑ p : Fin R × Fin q, ∑ p' : Fin R × Fin q,
        Fhat0 τ m F p p' * bv (zf (bL p.1 p.2)) * bv (zf (bR p'.1 p'.2)) := by
    unfold zbil
    rw [← Equiv.sum_comp finProdFinEquiv]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Equiv.sum_comp finProdFinEquiv]
    apply Finset.sum_congr rfl
    intro p' _
    simp [Fhat, bankL, bankR]
  rw [hre, bank_phase τ m F hm a (fun p => bv (zf (bL p.1 p.2))) (fun p => bv (zf (bR p.1 p.2)))
    (fun t i => bv (blockBits q (z ∘ portA (τ t).1) (τ t).2.1 i))
    (fun t j => bv (blockBits q (z ∘ portB (τ t).1) (τ t).2.2 j))
    (fun p => final_bL τ m rt hm hrt hz ha p.1 p.2) (fun p => final_bR τ m rt hm hrt hz ha p.1 p.2)]
  calc ∑ t, ∑ i, ∑ j, tileOf τ F a t i j * bv (blockBits q (z ∘ portA (τ t).1) (τ t).2.1 i) *
          bv (blockBits q (z ∘ portB (τ t).1) (τ t).2.2 j)
      = ∑ s : TileIdx w q, zbil (tileMat q (F a s.1) s.2.1 s.2.2)
          (blockBits q (z ∘ portA s.1) s.2.1)
          (blockBits q (z ∘ portB s.1) s.2.2) :=
        Equiv.sum_comp τ (fun s : TileIdx w q => zbil (tileMat q (F a s.1) s.2.1 s.2.2)
          (blockBits q (z ∘ portA s.1) s.2.1) (blockBits q (z ∘ portB s.1) s.2.2))
    _ = ∑ e, ∑ I : Fin (nblk (w e) q), ∑ J : Fin (nblk (w e) q),
          zbil (tileMat q (F a e) I J) (blockBits q (z ∘ portA e) I)
            (blockBits q (z ∘ portB e) J) := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro e _
        rw [Fintype.sum_prod_type]
    _ = ∑ e, zbil (F a e) (z ∘ portA e) (z ∘ portB e) := by
        apply Finset.sum_congr rfl
        intro e _
        exact zbil_tiles hq (F a e) _ _

/-- **The selected phase of Section 6.4, logical form.** On every operator supported on basis states
with clean scratch and one-hot indicators, the prepared dense module applies the selected
template phase `(-1)^{Σ_e a_eᵀ F_{sel,e} b_e}` and restores the scratch. -/
theorem bank_event (hq : 0 < q) (hm : IsBank m) (hrt : Tests m rt) {κ : Type*}
    (E : Matrix (Bits (BatchW H w M R q h K (ancN rt.k R))) κ ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Clean z ∧ ∃ a, OneHot z a) :
    listOp (pre τ m rt).reverse * listOp (czReg (Fhat τ m F) bankL bankR) * listOp (pre τ m rt) * E =
      mono id (fun z => sgn (selPhase F z)) * E := by
  rw [listOp_czReg, (actsAs_pre τ m rt).conj_diag (pre_reverse_mul τ m rt) _ E hE]
  apply mono_id_mul_congr E
  intro z k hzk
  obtain ⟨hc, a, ha⟩ := hE z k hzk
  rw [selPhase_of_oneHot F ha, phase_final τ m rt F hm hrt hq hc ha]

/-- **The selected phase of Section 6.4**, with the selected alternative `sel z`. -/
theorem bank_event_sel [NeZero M] (hq : 0 < q) (hm : IsBank m) (hrt : Tests m rt) {κ : Type*}
    (E : Matrix (Bits (BatchW H w M R q h K (ancN rt.k R))) κ ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Clean z ∧ ∃ a, OneHot z a) :
    listOp (pre τ m rt).reverse * listOp (czReg (Fhat τ m F) bankL bankR) * listOp (pre τ m rt) * E =
      mono id (fun z => sgn (∑ e, zbil (F (sel z) e) (z ∘ portA e) (z ∘ portB e))) * E := by
  rw [bank_event τ m rt F hq hm hrt E hE]
  apply mono_id_mul_congr E
  intro z k hzk
  obtain ⟨_, a, ha⟩ := hE z k hzk
  rw [selPhase_of_oneHot F ha, sel_eq ha]

/-- **The selected phase of Section 6.4, transported** along an injective wire map `f` into a larger
circuit: on every operator supported on states whose restriction to the gadget wires is good, the
mapped gate lists apply the selected template phase. -/
theorem bank_event_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : BatchW H w M R q h K (ancN rt.k R) → ι} (hf : Function.Injective f)
    (hq : 0 < q) (hm : IsBank m) (hrt : Tests m rt) {κ : Type*} (E : Matrix (Bits ι) κ ℂ)
    (hE : ∀ z k, E z k ≠ 0 → Good (z ∘ f)) :
    listOp ((pre τ m rt).reverse.map (Gate.map f)) *
        listOp ((czReg (Fhat τ m F) bankL bankR).map (Gate.map f)) *
        listOp ((pre τ m rt).map (Gate.map f)) * E =
      mono id (fun z => sgn (selPhase F (z ∘ f))) * E := by
  rw [listOp_map hf, listOp_map hf, listOp_map hf, ← liftOp_mul hf, ← liftOp_mul hf]
  have h1 := bank_event (K := K) τ m rt F hq hm hrt
    (projOn (Good (H := H) (w := w) (M := M) (R := R) (q := q) (h := h) (K := K)
      (ng := ancN rt.k R)))
    (fun z k hzk => projOn_supp Good z k hzk)
  rw [liftOp_mul_eq_of_projOn hf h1 E hE, liftOp_mono hf]
  have h2 : (fun z' : Bits ι => Function.extend f (id (z' ∘ f)) z') = id := by
    funext z'
    exact extend_comp_self hf z'
  rw [h2]

end Semantics

/-! ### Cost -/

section Cost

variable (τ : Fin h ≃ TileIdx w q) (m : Fin M → Fin h → Fin R × Fin R) (rt : Router R h)

lemma cost_loads : ((loads (K := K) τ m rt).map Gate.cost).sum = 0 := by
  apply List.sum_eq_zero
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨g, hg, rfl⟩ := hc
  simp only [loads, xorInto, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

lemma cost_map_route (f : RtW R h q rt.k → BatchW H w M R q h K (ancN rt.k R)) :
    (((rt.route (q := q)).map (Gate.map f)).map Gate.cost).sum =
      q * (2 * (rt.k * 2 ^ rt.k) + 3 * R) := by
  rw [List.map_map, ← rt.cost_route]
  congr 2
  funext g
  exact Gate.cost_map f g

/-- **Cost of the preparation**: two routing scatters, `q (2 k 2^k + 3R)` Toffoli gates each;
the copies and loads are Clifford. -/
theorem cost_pre : ((pre (K := K) τ m rt).map Gate.cost).sum =
    2 * (q * (2 * (rt.k * 2 ^ rt.k) + 3 * R)) := by
  simp only [pre, List.map_append, List.sum_append, cost_loads, cost_map_route]
  ring

lemma cost_pre_le : ((pre (K := K) τ m rt).map Gate.cost).sum ≤ 4 * q * ancN rt.k R := by
  rw [cost_pre]
  unfold ancN
  have e1 : 2 * (q * (2 * (rt.k * 2 ^ rt.k) + 3 * R)) =
      4 * (q * (rt.k * 2 ^ rt.k)) + 6 * (q * R) := by ring
  have e2 : 4 * q * (2 ^ rt.k + 2 * (rt.k * 2 ^ rt.k + 3 * R)) =
      4 * (q * 2 ^ rt.k) + 8 * (q * (rt.k * 2 ^ rt.k)) + 24 * (q * R) := by ring
  rw [e1, e2]
  omega

end Cost

end BatchW

end Bank

end Graded
