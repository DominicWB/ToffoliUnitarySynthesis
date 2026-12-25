import GradedSynthesis.Phys.Wrap
import GradedSynthesis.Desc.Corr

/-!
# Generic gadgets for the node circuit

* `mload inp fs`: one-hot decoder of the input wires `inp`, parity loads of the Boolean
  functions `fs k` into the load wires `k : K`, and the decoder reversed. It never changes the
  persistent wires and, on clean ancillas, leaves exactly `fs k (y ∘ inp)` on the load wires
  (`mload_persistent`, `mload_clean`). Cost `2 (2^m - 1)`.
* `ctrlT q tm`: a template of gates, gate `g` controlled by the wire `c` for `(g, c) ∈ tm`, with
  one clean ancilla `q` (`listOp_ctrlT`); as a resource-free step (`LFree.ctrlT`). Controls on the
  computed wires `K` of a `K ⊕ X` rest make it a selection over `K` (`ctrlTOp_selOpG`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded


namespace Node

/-! ### Frames and targets of parity loads -/

section Loads

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma frame_parityLoad' {L : ℕ} (e : Bits (Fin L) → ι) (fn : Bits (Fin L) → Bool) (t : ι) :
    Circ.Frame (Circ.parityLoad e fn t) (fun v => (∃ a, e a = v) ∨ v = t) := by
  intro g hg w hw
  simp only [Circ.parityLoad, List.mem_map] at hg
  obtain ⟨a, -, rfl⟩ := hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr rfl

lemma targets_parityLoad' {L : ℕ} (e : Bits (Fin L) → ι) (fn : Bits (Fin L) → Bool) (t : ι) :
    ∀ g ∈ Circ.parityLoad e fn t, ∀ v ∈ g.targets, v = t := by
  intro g hg v hv
  simp only [Circ.parityLoad, List.mem_map] at hg
  obtain ⟨a, -, rfl⟩ := hg
  simpa [Gate.targets] using hv

end Loads

/-! ### The multi-load -/

section MLoad

variable {P K : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] {m : ℕ}

/-- Indicator wires of a multi-load. -/
def indW (P K : Type) (m : ℕ) (a : Bits (Fin m)) : P ⊕ (K ⊕ Bits (Fin m)) := .inr (.inr a)

/-- Address wires of a multi-load. -/
def adrW (inp : Fin m → P) (i : Fin m) : P ⊕ (K ⊕ Bits (Fin m)) := .inl (inp i)

/-- Load wire `k`. -/
def ldW (P : Type) (m : ℕ) (k : K) : P ⊕ (K ⊕ Bits (Fin m)) := .inr (.inl k)

/-- The parity loads of all functions. -/
noncomputable def loadsL (fs : K → Bits (Fin m) → Bool) : List (Gate (P ⊕ (K ⊕ Bits (Fin m)))) :=
  (Finset.univ.toList : List K).flatMap fun k => Circ.parityLoad (indW P K m) (fs k) (ldW P m k)

/-- **The multi-load.** -/
noncomputable def mload (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) :
    List (Gate (P ⊕ (K ⊕ Bits (Fin m)))) :=
  Circ.decoder m (adrW inp) (indW P K m) ++ loadsL fs ++
    (Circ.decoder m (adrW inp) (indW P K m)).reverse

lemma indW_injective : Function.Injective (indW P K m) := by
  intro a b h; simpa [indW] using h

lemma mload_classical (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) :
    ∀ g ∈ mload inp fs, Circ.Classical g := by
  intro g hg
  simp only [mload, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · simp only [loadsL, List.mem_flatMap] at hg
    obtain ⟨k, -, hg⟩ := hg
    exact Circ.parityLoad_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg

lemma mload_targets (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) :
    ∀ g ∈ mload inp fs, ∀ v ∈ g.targets, ∃ q, v = Sum.inr q := by
  intro g hg v hv
  simp only [mload, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact ⟨_, rfl⟩
  · simp only [loadsL, List.mem_flatMap] at hg
    obtain ⟨k, -, hg⟩ := hg
    rw [targets_parityLoad' _ _ _ g hg v hv]
    exact ⟨_, rfl⟩
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact ⟨_, rfl⟩

/-- The multi-load never changes the persistent wires. -/
lemma mload_persistent (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool)
    (z : Bits (P ⊕ (K ⊕ Bits (Fin m)))) (v : P) :
    Circ.listFn (mload inp fs) z (.inl v) = z (.inl v) := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  obtain ⟨q, hq⟩ := mload_targets inp fs g hg _ hv
  cases hq

/-- The parallel loads on correct indicators. -/
lemma listFn_loadsL (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool)
    (z : Bits (P ⊕ (K ⊕ Bits (Fin m))))
    (hz : ∀ a, z (indW P K m a) = decide (z ∘ adrW inp = a)) :
    (∀ k, Circ.listFn (loadsL fs) z (ldW P m k) = xor (z (ldW P m k)) (fs k (z ∘ adrW inp))) ∧
      ∀ v, (∀ k, v ≠ ldW P m k) → Circ.listFn (loadsL fs) z v = z v := by
  have hpar := Circ.listFn_flatMap_disjoint (Finset.univ.toList : List K) (Finset.nodup_toList _)
    (fun k => Circ.parityLoad (indW P K m) (fs k) (ldW P m k)) (fun k v => v = ldW P m k)
    (fun v => ∃ a, indW P K m a = v)
    (fun k _ => (frame_parityLoad' _ _ _).mono fun w hw => by
      rcases hw with hw | hw
      · exact Or.inr hw
      · exact Or.inl hw)
    (fun k _ g hg w hw => targets_parityLoad' _ _ _ g hg w hw)
    (fun a _ b _ hab w h1 h2 => hab (by rw [h1] at h2; simpa [ldW] using h2))
    (fun k _ w h1 h2 => by obtain ⟨a, rfl⟩ := h2; simp [ldW, indW] at h1) z
  refine ⟨fun k => ?_, fun v hv => ?_⟩
  · rw [loadsL, hpar.1 k (Finset.mem_toList.2 (Finset.mem_univ k)) _ rfl,
      Circ.listFn_parityLoad (adrW inp) (indW P K m) (fs k) (ldW P m k)
        (fun a => by simp [indW, ldW]) z hz, Function.update_self]
  · exact hpar.2 v (fun k _ hk => hv k hk)

/-- **The multi-load on clean ancillas.** -/
lemma mload_clean (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) (y : Bits P) :
    Circ.listFn (mload inp fs) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (fun k => fs k (y ∘ inp)) fun _ => false) := by
  set z0 : Bits (P ⊕ (K ⊕ Bits (Fin m))) := Sum.elim y fun _ => false with hz0
  have hdec := Circ.listFn_decoder m (adrW inp) (indW P K m) indW_injective
    (fun i a => by simp [adrW, indW]) z0 (fun a => rfl)
  set z1 := Circ.listFn (Circ.decoder m (adrW inp) (indW P K m)) z0 with hz1
  -- the decoder keeps the address wires
  have hadr : z1 ∘ adrW inp = y ∘ inp := by
    funext i
    rw [Function.comp_apply, hdec.2 _ (fun a h => by simp [adrW, indW] at h)]
    rfl
  have hgood : ∀ a, z1 (indW P K m a) = decide (z1 ∘ adrW inp = a) := by
    intro a; rw [hdec.1 a, hadr]; rfl
  obtain ⟨hl1, hl2⟩ := listFn_loadsL inp fs z1 hgood
  set z2 := Circ.listFn (loadsL fs) z1 with hz2
  have hframe := Circ.decoder_frame m (adrW inp) (indW P K m)
  unfold mload
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply, ← hz1,
    ← hz2]
  funext v
  by_cases hv : (∃ i, adrW inp i = v) ∨ ∃ a, indW P K m a = v
  · -- inside the decoder's frame the loads changed nothing
    rw [Circ.listFn_congr_of_frame hframe.reverse z2 z1 (fun w hw => hl2 w (fun k hk => by
        rcases hw with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;> simp [adrW, indW, ldW] at hk)) v hv,
      hz1, Circ.listFn_reverse_apply]
    rcases hv with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  · rw [Circ.listFn_apply_of_frame hframe.reverse z2 v hv]
    rcases v with p | (k | a)
    · rw [hl2 _ (fun k h => by simp [ldW] at h), hdec.2 _ (fun a h => by simp [indW] at h)]
      rfl
    · show z2 (ldW P m k) = _
      rw [hl1 k, hadr, hdec.2 _ (fun a h => by simp [indW, ldW] at h)]
      exact Bool.false_xor _
    · exact absurd (Or.inr ⟨a, rfl⟩) hv

lemma cost_loadsL (fs : K → Bits (Fin m) → Bool) :
    ((loadsL (P := P) fs).map Gate.cost).sum = 0 := by
  unfold loadsL
  rw [Circ.sum_map_flatMap]
  apply List.sum_eq_zero
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hc
  exact Circ.cost_parityLoad _ _ _

lemma cost_mload (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) :
    ((mload inp fs).map Gate.cost).sum = 2 * (2 ^ m - 1) := by
  unfold mload
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, cost_loadsL,
    List.map_reverse, List.sum_reverse, Circ.cost_decoder]
  ring

lemma length_loadsL_le (fs : K → Bits (Fin m) → Bool) :
    (loadsL (P := P) fs).length ≤ Fintype.card K * 2 ^ m := by
  unfold loadsL
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((Finset.univ.toList : List K).map fun k =>
    (Circ.parityLoad (indW P K m) (fs k) (ldW P m k)).length) (2 ^ m) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact Circ.length_parityLoad_le _ _ _)
  simpa [Finset.length_toList] using h

/-- The length of the multi-load. -/
lemma length_mload_le (inp : Fin m → P) (fs : K → Bits (Fin m) → Bool) :
    (mload inp fs).length ≤ (4 + Fintype.card K) * 2 ^ m := by
  unfold mload
  simp only [List.length_append, List.length_reverse, Circ.length_decoder]
  have := length_loadsL_le (P := P) fs
  have h2 : 2 ^ (m + 1) - 1 ≤ 2 * 2 ^ m := by rw [pow_succ]; omega
  nlinarith

end MLoad

/-! ### Controlled templates -/

section CtrlT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A controlled template: gate `p.1` controlled by the wire `p.2`, with the clean ancilla `q`. -/
def ctrlT (q : ι) (tm : List (Gate ι × ι)) : List (Gate ι) := tm.flatMap fun p => p.1.ctrl p.2 q

/-- The operator of a controlled template (head first). -/
noncomputable def ctrlTOp : List (Gate ι × ι) → Op ι
  | [] => 1
  | p :: tm => ctrlTOp tm * ctrlOp p.2 p.1.op

/-- Well-formed controlled templates. -/
def CtrlOK (q : ι) (tm : List (Gate ι × ι)) : Prop :=
  ∀ p ∈ tm, p.2 ∉ p.1.wires ∧ q ∉ p.1.wires ∧ p.1.wires.Nodup ∧ p.2 ≠ q

lemma listOp_ctrlT (q : ι) : ∀ (tm : List (Gate ι × ι)), CtrlOK q tm →
    Circ.listOp (ctrlT q tm) * Circ.proj q false = ctrlTOp tm * Circ.proj q false
  | [], _ => by simp [ctrlT, ctrlTOp, Circ.listOp]
  | p :: tm, h => by
    obtain ⟨hc, hq, hnd, hcq⟩ := h p List.mem_cons_self
    have ih := listOp_ctrlT q tm (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
    rw [ctrlT, List.flatMap_cons, ← ctrlT, Circ.listOp_append, Matrix.mul_assoc,
      listOp_ctrl p.1 hc hq hnd hcq, ← proj_comm_ctrlOp_op p.1 hq hcq.symm, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, proj_comm_ctrlOp_op p.1 hq hcq.symm, ← Matrix.mul_assoc]
    rfl

lemma length_ctrlT_le (q : ι) (tm : List (Gate ι × ι)) :
    (ctrlT q tm).length ≤ 11 * tm.length := by
  induction tm with
  | nil => simp [ctrlT]
  | cons p tm ih =>
    rw [ctrlT, List.flatMap_cons, ← ctrlT, List.length_append, List.length_cons]
    have := Gate.length_ctrl_le p.2 q p.1
    omega

lemma cost_ctrlT (q : ι) (tm : List (Gate ι × ι)) :
    ((ctrlT q tm).map Gate.cost).sum ≤ 3 * tm.length := by
  induction tm with
  | nil => simp [ctrlT]
  | cons p tm ih =>
    rw [ctrlT, List.flatMap_cons, ← ctrlT, List.map_append, List.sum_append, List.length_cons]
    have := Gate.ctrl_cost_le p.2 q p.1
    omega

lemma wires_map' {κ : Type*} (f : ι → κ) (g : Gate ι) : (g.map f).wires = g.wires.map f := by
  cases g <;> rfl

lemma proj_mul_apply' (i : ι) (b : Bool) {γ : Type*} (A : Matrix (Bits ι) γ ℂ) (z : Bits ι)
    (x : γ) : (Circ.proj i b * A) z x = if z i = b then A z x else 0 := by
  unfold Circ.proj
  rw [mono_mul_apply, Finset.sum_eq_single z]
  · simp only [id, if_true]
    split_ifs <;> simp
  · intro y _ hy
    rw [if_neg (fun h => hy (by simpa [id] using h.symm))]
  · simp

/-- A clean wire is fixed by the projector onto `0`. -/
lemma proj_false_mul_bemb_zeroExt' {K : Type*} [Fintype K] [DecidableEq K] {i : K → ι}
    (q : ι) (hq : ∀ p, i p ≠ q) :
    Circ.proj q false * bemb (zeroExt i) = (bemb (zeroExt i) : Matrix (Bits ι) (Bits K) ℂ) := by
  ext z x
  rw [proj_mul_apply']
  split_ifs with h
  · rfl
  · rw [bemb_apply, if_neg]
    rintro rfl
    exact h (zeroExt_apply_of_not_mem _ _ (by rintro ⟨p, hp⟩; exact hq p hp))

lemma liftOp_ctrlOp' {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) (c : ι) (Xo : Op ι) :
    liftOp f (ctrlOp c Xo) = ctrlOp (f c) (liftOp f Xo) := by
  unfold ctrlOp
  rw [liftOp_add hf, liftOp_mul hf, Circ.proj_map hf, Circ.proj_map hf]

/-- Mapping a template along an injective wire map. -/
def mapT {κ : Type*} (f : ι → κ) (tm : List (Gate ι × ι)) : List (Gate κ × κ) :=
  tm.map fun p => (p.1.map f, f p.2)

lemma ctrlTOp_mapT {κ : Type*} [Fintype κ] [DecidableEq κ] {f : ι → κ}
    (hf : Function.Injective f) : ∀ tm : List (Gate ι × ι),
    ctrlTOp (mapT f tm) = liftOp f (ctrlTOp tm)
  | [] => by simp [mapT, ctrlTOp, liftOp_one hf]
  | p :: tm => by
    show ctrlTOp (mapT f tm) * ctrlOp (f p.2) (p.1.map f).op =
      liftOp f (ctrlTOp tm * ctrlOp p.2 p.1.op)
    rw [ctrlTOp_mapT hf tm, liftOp_mul hf, liftOp_ctrlOp' hf, Gate.op_map hf]

lemma ctrlOK_mapT {κ : Type*} {f : ι → κ} (hf : Function.Injective f)
    {tm : List (Gate ι × ι)} (h : ∀ p ∈ tm, p.2 ∉ p.1.wires ∧ p.1.wires.Nodup) (q' : κ)
    (hq' : ∀ v, f v ≠ q') : CtrlOK q' (mapT f tm) := by
  intro p hp
  simp only [mapT, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  obtain ⟨hc, hnd⟩ := h p₀ hp₀
  refine ⟨?_, ?_, ?_, hq' _⟩
  · rw [wires_map']
    intro hm
    obtain ⟨v, hv, hfv⟩ := List.mem_map.1 hm
    exact hc (hf hfv ▸ hv)
  · rw [wires_map']
    intro hm
    obtain ⟨v, -, hfv⟩ := List.mem_map.1 hm
    exact hq' v hfv
  · rw [wires_map']
    exact hnd.map hf

end CtrlT

/-! ### Controlled templates as resource-free steps -/

section CtrlStep

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

/-- **A controlled template on the remaining wires**, with one clean ancilla. -/
@[irreducible] noncomputable def LFree.ctrlT (tm : List (Gate X × X)) (htm : ∀ p ∈ tm, p.2 ∉ p.1.wires ∧ p.1.wires.Nodup) :
    LFree Lw X (fun _ => ctrlTOp tm) (3 * tm.length) 1 (11 * tm.length) := by
  set tm' : List (Gate ((Lw ⊕ X) ⊕ Unit) × ((Lw ⊕ X) ⊕ Unit)) :=
    mapT (Sum.inl ∘ Sum.inr) tm with htm'
  have hinj : Function.Injective (Sum.inl ∘ Sum.inr : X → (Lw ⊕ X) ⊕ Unit) :=
    Sum.inl_injective.comp Sum.inr_injective
  have hok : CtrlOK (Sum.inr () : (Lw ⊕ X) ⊕ Unit) tm' :=
    ctrlOK_mapT hinj htm _ (fun v h => by cases h)
  refine ⟨Unit, inferInstance, inferInstance, Circ.ofList (Node.ctrlT (Sum.inr ()) tm'), ?_, ?_, ?_,
    (Describes.ofList _).mono ?_⟩
  · apply transfers_ofList
    have hq : ∀ p : Lw ⊕ X, (Sum.inl p : (Lw ⊕ X) ⊕ Unit) ≠ Sum.inr () := fun p h => by cases h
    rw [cleanEmb_eq, ← proj_false_mul_bemb_zeroExt' (Sum.inr ()) hq, ← Matrix.mul_assoc,
      listOp_ctrlT _ tm' hok, Matrix.mul_assoc, proj_false_mul_bemb_zeroExt' (Sum.inr ()) hq,
      htm', ctrlTOp_mapT hinj, liftOp_comp Sum.inl_injective Sum.inr_injective,
      liftOp_mul_bemb_zeroExt Sum.inl_injective, selOpG_const]
  · rw [Circ.tcount_ofList]
    have := cost_ctrlT (Sum.inr () : (Lw ⊕ X) ⊕ Unit) tm'
    simp only [htm', mapT, List.length_map] at this
    exact_mod_cast this
  · simp
  · have := length_ctrlT_le (Sum.inr () : (Lw ⊕ X) ⊕ Unit) tm'
    simp only [htm', mapT, List.length_map] at this
    exact_mod_cast this

end CtrlStep

end Node

end Graded
