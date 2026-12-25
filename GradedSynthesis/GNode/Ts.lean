import GradedSynthesis.GNode.Basic

/-!
# Classical sub-gadgets of the timestamps

* `listFn_map`, `listFn_ccu`: classical gate lists along injective wire maps; compute, copy,
  uncompute.
* `zt ts`: a computation of the bit `[all wires of ts are 0]` into one output wire with a Toffoli
  ladder (linear cost), restoring its ancillas (`zt_persistent`, `zt_clean`), usable with the
  computed-wire wrappers.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

open Logical

/-! ### Classical lists along injective maps -/

section ListFn

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]

lemma extend_extend {f : ι → κ} (hf : Function.Injective f) (u v : Bits ι) (z : Bits κ) :
    Function.extend f u (Function.extend f v z) = Function.extend f u z := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [hf.extend_apply, hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb,
      Function.extend_apply' _ _ _ hb]

lemma listFn_map {f : ι → κ} (hf : Function.Injective f) : ∀ (gs : List (Gate ι)) (z : Bits κ),
    Circ.listFn (gs.map (Gate.map f)) z = Function.extend f (Circ.listFn gs (z ∘ f)) z
  | [], z => by simp [Circ.listFn, extend_comp_self hf]
  | g :: gs, z => by
    simp only [List.map_cons, Circ.listFn_cons, Function.comp_apply]
    rw [listFn_map hf gs, Gate.fn_map hf]
    have e : (Function.extend f (g.fn (z ∘ f)) z) ∘ f = g.fn (z ∘ f) := by
      funext a; exact hf.extend_apply _ _ a
    rw [e, extend_extend hf]

lemma cnot_fn_apply (a k : ι) (hak : a ≠ k) (z : Bits ι) :
    (Gate.cnot a k).fn z = Function.update z k (xor (z k) (z a)) := by
  funext v
  rw [show (Gate.cnot a k).fn z v = cnotFun a k z v from rfl, cnotFun_apply a k hak]
  by_cases hv : v = k
  · subst hv; simp
  · simp [hv, Function.update_of_ne hv]

/-- **Compute, copy, uncompute.** -/
lemma listFn_ccu (F : List (Gate ι)) (a k : ι) (hak : a ≠ k)
    (hF : Circ.Frame F (fun w => w ≠ k)) (z : Bits ι) :
    Circ.listFn (F ++ [Gate.cnot a k] ++ F.reverse) z =
      Function.update z k (xor (z k) (Circ.listFn F z a)) := by
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply]
  set z1 := Circ.listFn F z with hz1
  have hk1 : z1 k = z k := Circ.listFn_apply_of_frame hF z k (fun h => h rfl)
  have hc : Circ.listFn [Gate.cnot a k] z1 = Function.update z1 k (xor (z1 k) (z1 a)) := by
    simp only [Circ.listFn_cons, Circ.listFn, Function.comp_apply, id]
    exact cnot_fn_apply a k hak z1
  rw [hc]
  funext v
  by_cases hv : v = k
  · subst hv
    rw [Circ.listFn_apply_of_frame hF.reverse _ v (fun h => h rfl), Function.update_self,
      Function.update_self, hk1]
  · rw [Circ.listFn_congr_of_frame hF.reverse _ z1 (fun w hw => Function.update_of_ne hw _ _) v hv,
      hz1, Circ.listFn_reverse_apply, Function.update_of_ne hv]

end ListFn

/-! ### The zero test -/

section ZeroTest

variable {P : Type} [Fintype P] [DecidableEq P]

/-- Ancillas of the zero test: two extra clean wires and the ladder. -/
abbrev ZS (ts : List P) := Fin 2 ⊕ Fin (AmpRefl.rest ts).length

/-- The gadget wires inside `P ⊕ (output ⊕ ancillas)`. -/
def ztφ (ts : List P) : (P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length → P ⊕ (Fin 1 ⊕ ZS ts)
  | .inl (.inl p) => .inl p
  | .inl (.inr e) => .inr (.inr (.inl e))
  | .inr j => .inr (.inr (.inr j))

lemma ztφ_injective (ts : List P) : Function.Injective (ztφ ts) := by
  rintro ((a | a) | a) ((b | b) | b) h <;> simp_all [ztφ]

/-- The output wire of the zero test. -/
def ztOut (ts : List P) : P ⊕ (Fin 1 ⊕ ZS ts) := .inr (.inl 0)

/-- The forward part (negations and the AND-ladder). -/
def ztF (ts : List P) : List (Gate (P ⊕ (Fin 1 ⊕ ZS ts))) :=
  (ReflGadget.fwd (Sum.inr 0) (AmpRefl.rest ts)).map (Gate.map (ztφ ts))

/-- **The zero test**: `out ^= [all wires of ts are 0]`. -/
def zt (ts : List P) : List (Gate (P ⊕ (Fin 1 ⊕ ZS ts))) :=
  ztF ts ++ [Gate.cnot (ztφ ts (ReflGadget.lastAnc (AmpRefl.rest ts) (AmpRefl.rest_ne_nil ts)))
    (ztOut ts)] ++ (ztF ts).reverse

lemma ztφ_ne_out (ts : List P) (u : (P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length) :
    ztφ ts u ≠ ztOut ts := by
  rcases u with (a | a) | a <;> simp [ztφ, ztOut]

lemma frame_ztF (ts : List P) : Circ.Frame (ztF ts) (fun w => w ≠ ztOut ts) := by
  intro g hg w hw
  simp only [ztF, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  rw [wires_map', List.mem_map] at hw
  obtain ⟨u, -, rfl⟩ := hw
  exact ztφ_ne_out ts u

lemma zt_classical (ts : List P) : ∀ g ∈ zt ts, Circ.Classical g := by
  intro g hg
  simp only [zt, ztF, List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hg
  rcases hg with (⟨g₀, hg₀, rfl⟩ | rfl) | ⟨g₀, hg₀, rfl⟩
  · have := ReflGadget.fwd_classical _ _ g₀ hg₀
    cases g₀ <;> first | trivial | exact this
  · trivial
  · have := ReflGadget.fwd_classical _ _ g₀ hg₀
    cases g₀ <;> first | trivial | exact this

lemma zt_apply (ts : List P) (z : Bits (P ⊕ (Fin 1 ⊕ ZS ts))) :
    Circ.listFn (zt ts) z = Function.update z (ztOut ts) (xor (z (ztOut ts))
      (Circ.listFn (ztF ts) z
        (ztφ ts (ReflGadget.lastAnc (AmpRefl.rest ts) (AmpRefl.rest_ne_nil ts))))) :=
  listFn_ccu _ _ _ (ztφ_ne_out ts _) (frame_ztF ts) z

lemma zt_persistent (ts : List P) (z : Bits (P ⊕ (Fin 1 ⊕ ZS ts))) (v : P) :
    Circ.listFn (zt ts) z (.inl v) = z (.inl v) := by
  rw [zt_apply, Function.update_of_ne (by simp [ztOut])]

lemma zt_last (ts : List P) (hnd : ts.Nodup) (y : Bits P) :
    Circ.listFn (ztF ts) (Sum.elim y fun _ => false)
        (ztφ ts (ReflGadget.lastAnc (AmpRefl.rest ts) (AmpRefl.rest_ne_nil ts))) =
      ts.all fun w => !y w := by
  unfold ztF
  rw [listFn_map (ztφ_injective ts), (ztφ_injective ts).extend_apply]
  have e : ((Sum.elim y fun _ => false : Bits (P ⊕ (Fin 1 ⊕ ZS ts))) ∘ ztφ ts) =
      zeroExt Sum.inl (Sum.elim y fun _ => false : Bits (P ⊕ Fin 2)) := by
    rw [zeroExt_inl_eq]
    funext u
    rcases u with (a | a) | a <;> rfl
  rw [e, ReflGadget.fwd_apply_last _ _ _ (AmpRefl.nodup_tested hnd)]
  simp [AmpRefl.rest, List.all_map, Function.comp_def]

/-- **The zero test on clean ancillas.** -/
lemma zt_clean (ts : List P) (hnd : ts.Nodup) (y : Bits P) :
    Circ.listFn (zt ts) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (fun _ => ts.all fun w => !y w) fun _ => false) := by
  rw [zt_apply, zt_last ts hnd]
  funext v
  rcases v with p | (o | s)
  · rw [Function.update_of_ne (by simp [ztOut])]; rfl
  · have ho : (Sum.inr (Sum.inl o) : P ⊕ (Fin 1 ⊕ ZS ts)) = ztOut ts := by
      simp [ztOut, Subsingleton.elim o 0]
    rw [ho, Function.update_self]
    simp [ztOut]
  · rw [Function.update_of_ne (by simp [ztOut])]; rfl

lemma cost_le_length {ι : Type} (gs : List (Gate ι)) : (gs.map Gate.cost).sum ≤ gs.length := by
  have : ∀ g : Gate ι, g.cost ≤ 1 := by intro g; cases g <;> simp [Gate.cost]
  calc (gs.map Gate.cost).sum ≤ (gs.map fun _ => 1).sum := List.sum_le_sum (fun g _ => this g)
    _ = gs.length := by simp

lemma length_zt_le (ts : List P) : (zt ts).length ≤ 4 * ts.length + 7 := by
  have hl : (AmpRefl.rest ts).length = ts.length + 1 := AmpRefl.length_rest ts
  have hf : (ReflGadget.fwd (Sum.inr 0 : P ⊕ Fin 2) (AmpRefl.rest ts)).length =
      2 * (AmpRefl.rest ts).length + 1 := by
    simp [ReflGadget.fwd, Circ.length_andChain _ _ _ (by simp :
      ((AmpRefl.rest ts).map (Sum.inl : P ⊕ Fin 2 → (P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length)).length
      = ((List.finRange (AmpRefl.rest ts).length).map
        (Sum.inr : Fin (AmpRefl.rest ts).length → (P ⊕ Fin 2) ⊕ Fin (AmpRefl.rest ts).length)).length)]
    ring
  simp only [zt, ztF, List.length_append, List.length_reverse, List.length_map,
    List.length_singleton, hf, hl]
  omega

lemma cost_zt (ts : List P) : ((zt ts).map Gate.cost).sum ≤ 4 * ts.length + 7 :=
  (cost_le_length _).trans (length_zt_le ts)

lemma card_ZS (ts : List P) : Fintype.card (ZS ts) = ts.length + 3 := by
  simp [ZS, AmpRefl.length_rest]; ring

end ZeroTest

/-! ### Generic facts on conditioned permutations -/

section Perm

variable {Y : Type} [Fintype Y] [DecidableEq Y]

lemma Pres_mono_perm (φ : Bits Y → Bits Y) {β : Type*} (f : Bits Y → β)
    (hf : ∀ z, f (φ z) = f z) : Pres (mono φ (fun _ => (1 : ℂ))) f := by
  intro r r' h
  rw [mono_apply] at h
  split_ifs at h with hr
  · rw [hr, hf]
  · exact absurd rfl h

lemma condOp_mono_perm (f : Bits Y → Bool) (φ : Bits Y → Bits Y) (hf : ∀ z, f (φ z) = f z) :
    condOp f (mono φ (fun _ => (1 : ℂ))) = mono (fun z => if f z then φ z else z) (fun _ => 1) := by
  ext r r'
  rw [condOp_apply, mono_apply, mono_apply]
  by_cases hr : f r
  · rw [if_pos hr]
    by_cases hr' : f r'
    · rw [if_pos hr']
    · rw [if_neg hr']
      have h1 : r ≠ φ r' := fun h => hr' (by rw [← hf r', ← h, hr])
      have h2 : r ≠ r' := fun h => hr' (h ▸ hr)
      rw [if_neg h1, if_neg h2]
  · rw [if_neg hr]
    by_cases hr' : f r'
    · rw [if_pos hr']
      have h1 : r ≠ φ r' := fun h => hr (by rw [h, hf r', hr'])
      have h2 : r ≠ r' := fun h => hr (h ▸ hr')
      rw [if_neg h1, Matrix.one_apply_ne h2]
    · rw [if_neg hr', Matrix.one_apply]

lemma gsub_condOp {K : Type*} (g : Bits Y → K) (Q : K → Bits Y → Bool) (A : Op Y) :
    gsub g (fun k => condOp (Q k) A) = condOp (fun r => Q (g r) r) A := by
  ext r r'
  simp only [gsub, Matrix.of_apply, condOp_apply]

lemma condOp_inl_split {L : Type} [Fintype L] [DecidableEq L] (Q : Bits L → Bits Y → Bool)
    (A : Op Y) :
    condOp (fun r : Bits (L ⊕ Y) => Q (r ∘ Sum.inl) (r ∘ Sum.inr)) (liftOp Sum.inr A) =
      selOpG fun kv => condOp (Q kv) A := by
  ext r r'
  rw [condOp_apply, liftOp_apply Sum.inr_injective]
  simp only [selOpG, Matrix.of_apply, condOp_apply]
  have hag : AgreeOff (Sum.inr : Y → L ⊕ Y) r r' ↔ r ∘ Sum.inl = r' ∘ Sum.inl := by
    constructor
    · intro hA; funext y; exact hA (.inl y) (by rintro ⟨a, ha⟩; cases ha)
    · intro hA v hv
      rcases v with y | x
      · exact congrFun hA y
      · exact absurd ⟨x, rfl⟩ hv
  by_cases hrr : r ∘ Sum.inl = r' ∘ Sum.inl
  · rw [if_pos (hag.2 hrr), if_pos hrr]
    split_ifs
    · rfl
    · rw [← selOpG_one]
      simp only [selOpG, Matrix.of_apply, if_pos hrr]
  · rw [if_neg (fun h => hrr (hag.1 h)), if_neg hrr]
    split_ifs
    · rfl
    · rw [Matrix.one_apply_ne]
      intro h; exact hrr (by rw [h])

lemma maskT_xs {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (rw : Fin m → ι) (L : List (Fin m))
    (kv : Bits (Fin m)) :
    maskT (L.map fun i => (Gate.x (rw i), i)) kv =
      Circ.listOp ((L.filter fun i => kv i).map fun i => Gate.x (rw i)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    show maskT (L.map _) kv * _ = _
    rw [ih]
    by_cases hi : kv i
    · rw [if_pos hi, List.filter_cons_of_pos hi]
      rfl
    · rw [if_neg hi, List.filter_cons_of_neg hi, Matrix.mul_one]

end Perm

/-! ### The timestamp transposition -/

section TsSwap

variable {t : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- Timestamp, piece work and data. -/
abbrev ZT (t : ℕ) (W D : Type) := Fin t ⊕ (W ⊕ D)

/-- XOR of `κ` into the timestamp. -/
def xorTs (κ : Bits (Fin t)) (z : Bits (ZT t W D)) : Bits (ZT t W D) :=
  Sum.elim (fun i => xor (z (Sum.inl i)) (κ i)) (z ∘ Sum.inr)

/-- `X^κ` on the timestamp. -/
def xsZ (κ : Bits (Fin t)) : List (Gate (ZT t W D)) :=
  ((List.finRange t).filter fun i => κ i).map fun i => Gate.x (Sum.inl i)

lemma listOp_xsZ (κ : Bits (Fin t)) :
    Circ.listOp (xsZ (W := W) (D := D) κ) = mono (xorTs κ) (fun _ => 1) := by
  have hcl : ∀ g ∈ xsZ (W := W) (D := D) κ, Circ.Classical g := by
    intro g hg
    simp only [xsZ, List.mem_map] at hg
    obtain ⟨i, -, rfl⟩ := hg
    trivial
  rw [Circ.listOp_classical _ hcl]
  congr 1
  funext z v
  have e : xsZ (W := W) (D := D) κ =
      (((List.finRange t).filter fun i => κ i).map Sum.inl).map Gate.x := by
    simp [xsZ, List.map_map, Function.comp_def]
  have hnd : (((List.finRange t).filter fun i => κ i).map
      (Sum.inl : Fin t → ZT t W D)).Nodup :=
    ((List.nodup_finRange t).filter _).map Sum.inl_injective
  rw [e]
  rcases v with i | v
  · by_cases hi : κ i
    · rw [LabelGadget.listFn_xList_mem _ hnd _ _ (by simp [hi])]
      simp [xorTs, hi]
    · rw [LabelGadget.listFn_xList_not_mem _ _ _ (by simp [hi])]
      simp [xorTs, hi]
  · rw [LabelGadget.listFn_xList_not_mem _ _ _ (by simp)]
    rfl

/-- The timestamp is `0` or `κ`. -/
def tsOK (κ : Bits (Fin t)) (z : Bits (ZT t W D)) : Bool :=
  decide (z ∘ Sum.inl = zb ∨ z ∘ Sum.inl = κ)

/-- The piece work. -/
def workZ (z : Bits (ZT t W D)) : Bits W := z ∘ Sum.inr ∘ Sum.inl

lemma xorTs_inl (κ : Bits (Fin t)) (z : Bits (ZT t W D)) :
    (xorTs κ z) ∘ Sum.inl = fun i => xor (z (Sum.inl i)) (κ i) := rfl

lemma tsOK_xorTs (κ : Bits (Fin t)) (z : Bits (ZT t W D)) : tsOK κ (xorTs κ z) = tsOK κ z := by
  unfold tsOK
  rw [xorTs_inl]
  have e1 : ((fun i => xor (z (Sum.inl i)) (κ i)) = zb) ↔ z ∘ Sum.inl = κ := by
    constructor
    · intro h; funext i; have := congrFun h i; simp [zb] at this
      simpa using this
    · intro h; funext i; have := congrFun h i; simp [zb, ← this]
  have e2 : ((fun i => xor (z (Sum.inl i)) (κ i)) = κ) ↔ z ∘ Sum.inl = zb := by
    constructor
    · intro h; funext i; have := congrFun h i; simp [zb] at this ⊢
      cases hz : z (Sum.inl i) <;> cases hk : κ i <;> simp_all
    · intro h; funext i; have := congrFun h i; simp [zb] at this; simp [this]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, e1, e2]
  tauto

lemma tsSwapFn_eq (κ : Bits (Fin t)) (hκ : κ ≠ zb) (z : Bits (ZT t W D)) :
    tsSwapFn κ z = if (!decide (workZ z = zb) && tsOK κ z) then xorTs κ z else z := by
  unfold tsSwapFn tsOK workZ
  by_cases hw : z ∘ Sum.inr ∘ Sum.inl = zb
  · simp [hw]
  · rw [if_neg hw]
    by_cases h0 : z ∘ Sum.inl = zb
    · rw [if_pos h0]
      simp only [hw, h0, decide_false, Bool.not_false, true_or, decide_true, Bool.and_self,
        if_true]
      funext v
      rcases v with i | v
      · have := congrFun h0 i
        simp only [Function.comp_apply, zb] at this
        simp [xorTs, this]
      · rfl
    · rw [if_neg h0]
      by_cases h1 : z ∘ Sum.inl = κ
      · rw [if_pos h1]
        simp only [hw, h1, decide_false, Bool.not_false, or_true, decide_true, Bool.and_self,
          if_true]
        funext v
        rcases v with i | v
        · have := congrFun h1 i
          simp only [Function.comp_apply] at this
          simp [xorTs, this, zb]
        · rfl
      · rw [if_neg h1]
        simp [hw, h0, h1]

/-- **The timestamp transposition as a conditioned XOR.** -/
lemma tsSwap_eq_condOp (κ : Bits (Fin t)) (hκ : κ ≠ zb) :
    (tsSwap κ : Op (ZT t W D)) =
      condOp (fun z => !decide (workZ z = zb) && tsOK κ z) (mono (xorTs κ) (fun _ => 1)) := by
  rw [condOp_mono_perm]
  · unfold tsSwap
    congr 1
    funext z
    exact tsSwapFn_eq κ hκ z
  · intro z
    rw [tsOK_xorTs]
    rfl

end TsSwap

/-! ### The timestamp transposition as a resource-free step -/

section TsGadget

variable {t : ℕ} {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
variable {Lw : Type} [Fintype Lw] [DecidableEq Lw]

/-- `X` on the timestamp bits, keyed by the bit index (the first two wires are control bits). -/
def tm₂ : List (Gate (Fin 1 ⊕ ZT t W D) × Fin t) :=
  (List.finRange t).map fun i => (Gate.x (Sum.inr (Sum.inl i)), i)

/-- The innermost template. -/
def tmI : List (Gate (Fin 1 ⊕ (Fin 1 ⊕ ZT t W D)) × Fin t) :=
  (tm₂ (W := W) (D := D)).map fun p => (p.1.map Sum.inr, p.2)

/-- Inputs of the innermost keys: the adjoint label wire and the computed control bit. -/
def inpI (wa : Lw) : Fin 1 ⊕ Fin 1 → Lw ⊕ (Fin 1 ⊕ (Fin 1 ⊕ ZT t W D)) :=
  Sum.elim (fun _ => Sum.inl wa) (fun _ => Sum.inr (Sum.inl 0))

/-- The innermost keys. -/
def fsI (κA : Bool → Bits (Fin t)) (i : Fin t) (v : Bits (Fin 1 ⊕ Fin 1)) : Bool :=
  v (Sum.inr 0) && κA (v (Sum.inl 0)) i

lemma tmI_nodup : ∀ p ∈ (tmI (t := t) (W := W) (D := D)), p.1.wires.Nodup := by
  intro p hp
  simp only [tmI, tm₂, List.map_map, List.mem_map] at hp
  obtain ⟨i, -, rfl⟩ := hp
  simp [Gate.wires, Gate.map]

/-- **`X^κ` on the timestamp controlled by a bit.** -/
@[irreducible] noncomputable def LFree.xorCtl (wa : Lw) (κA : Bool → Bits (Fin t)) :
    LFree Lw (Fin 1 ⊕ (Fin 1 ⊕ ZT t W D))
      (fun x => selOpG fun qv : Bits (Fin 1) =>
        if qv 0 then liftOp Sum.inr (mono (xorTs (κA (x wa))) (fun _ => 1)) else 1)
      (3 * t + 16) (t + 5) (19 * t + 32) := by
  have h := LFree.condT (Lw := Lw) (X := Fin 1 ⊕ (Fin 1 ⊕ ZT t W D)) (K := Fin t)
    (inpI wa) (fsI κA) tmI tmI_nodup
    (by
      intro x p hp
      simp only [tmI, List.mem_map] at hp
      obtain ⟨q, -, rfl⟩ := hp
      simp only
      rw [Gate.op_map Sum.inr_injective]
      apply Pres.liftOp Sum.inr_injective
      intro z z' hz
      have e : z (Sum.inl 0) = z' (Sum.inl 0) := hz (.inl 0) (by rintro ⟨a, ha⟩; cases ha)
      funext i
      simp only [fsI, inpI, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, e])
  refine (h.congrM fun x => ?_).weaken ?_ ?_ ?_
  · unfold tmI
    simp only [maskT_mapInr]
    have e := gsub_liftOp_inr (X := Fin 1 ⊕ ZT t W D) (Y := Fin 1)
      (fun qv i => qv 0 && κA (x wa) i) (fun kv => Node.maskT (tm₂ (W := W) (D := D)) kv)
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · refine congrArg selOpG (funext fun qv => ?_)
      unfold tm₂
      rw [maskT_xs (fun i => (Sum.inr (Sum.inl i) : Fin 1 ⊕ ZT t W D))]
      by_cases hq : qv 0
      · rw [if_pos hq]
        simp only [hq, Bool.true_and]
        rw [← listOp_xsZ, ← Circ.listOp_map Sum.inr_injective]
        unfold xsZ
        rw [List.map_map]
        rfl
      · rw [if_neg hq]
        simp only [Bool.not_eq_true] at hq
        simp only [hq, Bool.false_and, List.filter_false, List.map_nil]
        rfl
  · simp [tmI, tm₂]
    norm_num
  · simp [Fintype.card_fin]
    linarith
  · simp [tmI, tm₂, Fintype.card_sum, Fintype.card_fin]
    norm_num
    linarith

/-- Inputs of the middle test: adjoint and enable label wires, the zero-test bit, the
timestamp. -/
abbrev IM (t : ℕ) := (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin t)

/-- Input wires of the middle test. -/
def inpM (wa we : Lw) : IM t → Lw ⊕ (Fin 1 ⊕ ZT t W D) :=
  Sum.elim (Sum.elim (fun _ => Sum.inl wa) (fun _ => Sum.inl we))
    (Sum.elim (fun _ => Sum.inr (Sum.inl 0)) (fun i => Sum.inr (Sum.inr (Sum.inl i))))

/-- The middle test: enabled, work not clean, timestamp `0` or `κ`. -/
def fsM (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t)) (_ : Fin 1) (v : Bits (IM t)) :
    Bool :=
  P (v (Sum.inl (Sum.inl 0))) (v (Sum.inl (Sum.inr 0))) && !v (Sum.inr (Sum.inl 0)) &&
    decide ((fun i => v (Sum.inr (Sum.inr i))) = zb ∨
      (fun i => v (Sum.inr (Sum.inr i))) = κA (v (Sum.inl (Sum.inl 0))))

lemma fsM_eq (wa we : Lw) (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t)) (x : Bits Lw)
    (r : Bits (Fin 1 ⊕ ZT t W D)) :
    fsM P κA 0 ((Sum.elim x r : Bits (Lw ⊕ (Fin 1 ⊕ ZT t W D))) ∘ inpM wa we) =
      (P (x wa) (x we) && !r (Sum.inl 0) && tsOK (κA (x wa)) (r ∘ Sum.inr)) := rfl

lemma card_IM : Fintype.card (IM t) = t + 3 := by
  simp [IM, Fintype.card_sum, Fintype.card_fin]; ring

/-- **The middle layer**: `X^κ` conditioned on `enabled ∧ ¬kw ∧ ts ∈ {0, κ}`, as a selection over
the zero-test bit `kw`. -/
@[irreducible] noncomputable def LFree.tsMid (wa we : Lw) (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t)) :
    LFree Lw (Fin 1 ⊕ ZT t W D)
      (fun x => selOpG fun kv : Bits (Fin 1) =>
        condOp (fun z => P (x wa) (x we) && !kv 0 && tsOK (κA (x wa)) z)
          (mono (xorTs (κA (x wa))) (fun _ => 1)))
      (3 * t + 16 + 4 * 2 ^ (t + 3)) (t + 6 + 2 ^ (t + 3)) (19 * t + 32 + 10 * 2 ^ (t + 3)) := by
  have hI := LFree.xorCtl (W := W) (D := D) wa κA
  have hB := LFree.computedR (mloadI (inpM (W := W) (D := D) wa we) (fsM P κA))
    (fun g hg => mload_classical _ _ g hg)
    (fun x r => fun i => fsM P κA i (Sum.elim x r ∘ inpM wa we))
    (fun z v => mload_persistent _ _ z v)
    (fun y => by rw [mloadI_clean]; simp only [Sum.elim_comp_inl_inr]) hI
    (by
      intro x qv r r' hne
      funext i
      rw [Subsingleton.elim i 0, fsM_eq, fsM_eq]
      by_cases hq : qv 0
      · rw [if_pos hq, liftOp_apply Sum.inr_injective] at hne
        split_ifs at hne with hag
        · rw [mono_apply] at hne
          split_ifs at hne with hrr
          · have e : r (Sum.inl 0) = r' (Sum.inl 0) := hag (.inl 0) (by rintro ⟨a, ha⟩; cases ha)
            rw [e, hrr, tsOK_xorTs]
          · exact absurd rfl hne
        · exact absurd rfl hne
      · rw [if_neg hq] at hne
        have : r = r' := by
          by_contra hrr
          exact hne (Matrix.one_apply_ne hrr)
        rw [this])
  refine (hB.congrM fun x => ?_).weaken ?_ ?_ ?_
  · show gsub (fun r => fun i => fsM P κA i (Sum.elim x r ∘ inpM wa we))
      (fun qv : Bits (Fin 1) => if qv 0 then
        liftOp Sum.inr (mono (xorTs (κA (x wa))) (fun _ => 1)) else 1) = _
    rw [gsub_ite]
    have e : (fun r : Bits (Fin 1 ⊕ ZT t W D) => (fun i : Fin 1 =>
        fsM P κA i ((Sum.elim x r : Bits (Lw ⊕ (Fin 1 ⊕ ZT t W D))) ∘ inpM wa we)) 0) =
        fun r => (fun kv : Bits (Fin 1) => fun z : Bits (ZT t W D) =>
          P (x wa) (x we) && !kv 0 && tsOK (κA (x wa)) z) (r ∘ Sum.inl) (r ∘ Sum.inr) := by
      funext r; rfl
    rw [e]
    exact condOp_inl_split (fun kv z => P (x wa) (x we) && !kv 0 && tsOK (κA (x wa)) z) _
  · rw [cost_mloadI, card_IM]
    have h2 : ((2 ^ (t + 3) - 1 : ℕ) : ℝ) ≤ 2 ^ (t + 3) := by
      have := Nat.sub_le (2 ^ (t + 3)) 1
      exact_mod_cast this
    push_cast at h2 ⊢
    linarith
  · rw [card_IM]
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    push_cast
    linarith
  · have h1 : (mloadI (inpM (W := W) (D := D) wa we) (fsM P κA)).length ≤ (4 + 1) * 2 ^ (t + 3) :=
      calc (mloadI (inpM (W := W) (D := D) wa we) (fsM P κA)).length
          ≤ (4 + Fintype.card (Fin 1)) * 2 ^ Fintype.card (IM t) := length_mloadI_le _ _
        _ = (4 + 1) * 2 ^ (t + 3) := by rw [card_IM, Fintype.card_fin]
    have h2 : ((mloadI (inpM (W := W) (D := D) wa we) (fsM P κA)).length : ℝ) ≤
        ((4 + 1) * 2 ^ (t + 3) : ℕ) := by exact_mod_cast h1
    push_cast at h2
    linarith

/-- The piece work wires of the timestamp layout. -/
noncomputable def tsWork : List (Lw ⊕ ZT t W D) :=
  (Finset.univ.toList : List W).map fun w => Sum.inr (Sum.inr (Sum.inl w))

lemma tsWork_nodup : (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).Nodup :=
  (Finset.nodup_toList _).map (fun a b h => by simpa using h)

lemma tsWork_all (x : Bits Lw) (r : Bits (ZT t W D)) :
    ((tsWork (Lw := Lw) (t := t) (W := W) (D := D)).all fun w =>
      !(Sum.elim x r : Bits (Lw ⊕ ZT t W D)) w) = decide (workZ r = zb) := by
  apply Bool.eq_iff_iff.2
  simp only [tsWork, List.all_map, List.all_eq_true, Finset.mem_toList, Finset.mem_univ,
    true_implies, Function.comp_apply, Sum.elim_inr, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h; funext w; exact h w
  · intro h w; exact congrFun h w

/-- **The conditioned timestamp transposition** `P(a, e) ? tsSwap κ(a) : 1`. -/
@[irreducible] noncomputable def LFree.tsSwapG (wa we : Lw) (P : Bool → Bool → Bool) (κA : Bool → Bits (Fin t))
    (hκ : ∀ b, κA b ≠ zb) :
    LFree Lw (ZT t W D) (fun x => if P (x wa) (x we) then tsSwap (κA (x wa)) else 1)
      (3 * t + 30 + 4 * 2 ^ (t + 3) + 8 * Fintype.card W)
      (t + 10 + 2 ^ (t + 3) + Fintype.card W)
      (19 * t + 46 + 10 * 2 ^ (t + 3) + 8 * Fintype.card W) := by
  have hM := LFree.tsMid (W := W) (D := D) wa we P κA
  have hO := LFree.computedR (zt (tsWork (Lw := Lw) (t := t) (W := W) (D := D)))
    (zt_classical _) (fun x r => fun _ =>
      (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).all fun w =>
        !(Sum.elim x r : Bits (Lw ⊕ ZT t W D)) w)
    (zt_persistent _)
    (fun y => by rw [zt_clean _ tsWork_nodup]; simp only [Sum.elim_comp_inl_inr]) hM
    (by
      intro x kv
      apply Pres.condOp
      apply Pres_mono_perm
      intro z
      funext i
      rw [tsWork_all, tsWork_all]
      rfl)
  refine (hO.congrM fun x => ?_).weaken ?_ ?_ ?_
  · show gsub (fun r => fun _ : Fin 1 => (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).all
        fun w => !(Sum.elim x r : Bits (Lw ⊕ ZT t W D)) w)
      (fun kv : Bits (Fin 1) => condOp (fun z => P (x wa) (x we) && !kv 0 &&
        tsOK (κA (x wa)) z) (mono (xorTs (κA (x wa))) (fun _ => 1))) = _
    rw [gsub_condOp]
    simp only [tsWork_all]
    by_cases hP : P (x wa) (x we)
    · rw [if_pos hP, tsSwap_eq_condOp _ (hκ _)]
      simp only [hP, Bool.true_and]
    · rw [if_neg hP]
      simp only [Bool.not_eq_true] at hP
      simp only [hP, Bool.false_and]
      exact condOp_false _
  · have hc := cost_zt (tsWork (Lw := Lw) (t := t) (W := W) (D := D))
    have hl : (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).length = Fintype.card W := by
      simp [tsWork]
    rw [hl] at hc
    have hc' : (((zt (tsWork (Lw := Lw) (t := t) (W := W) (D := D))).map Gate.cost).sum : ℝ) ≤
        4 * Fintype.card W + 7 := by exact_mod_cast hc
    linarith
  · have hl : (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).length = Fintype.card W := by
      simp [tsWork]
    rw [card_ZS, hl]
    simp only [Fintype.card_fin]
    push_cast
    linarith
  · have hl : (tsWork (Lw := Lw) (t := t) (W := W) (D := D)).length = Fintype.card W := by
      simp [tsWork]
    have hc := length_zt_le (tsWork (Lw := Lw) (t := t) (W := W) (D := D))
    rw [hl] at hc
    have hc' : ((zt (tsWork (Lw := Lw) (t := t) (W := W) (D := D))).length : ℝ) ≤
        4 * Fintype.card W + 7 := by exact_mod_cast hc
    linarith

end TsGadget

end Node

end Graded
