import GradedSynthesis.Semantics.SelTeleport

/-!
# Split loads and teleportation through a module selected by a split label

A preserved label of `Lz + Lh` wires is split into a *low* part (`Lz` wires, the external
label's column index) and a *high* part (`Lh` wires: the external label's row index together
with the internal address). The high part has one-hot indicators `eh`. The low
part has separate indicators `ez` (`2^{Lz}` wires). A table bit `f(x)` is loaded into a clean wire
`t` by the **split load** (`Circ.sload`): for every low value `c`, write the candidate
`⊕_{a : f(c, a) = 1} eh_a` into one clean scratch wire `s` (CNOTs), XOR `ez_c ∧ s` into `t`
(one Toffoli), and erase the candidate. On every input whose indicators are correct and whose
scratch is clean this XORs exactly `f(x)` into `t`. It uses `2^{Lz}` Toffoli gates, one scratch
wire, and no indicator array of the whole label (as in Section 7.5, the flags
`g_ab = [i=a][y=b]` of Eq. (220) do not include the column index `j`). Split loads are used by the
construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md).

`selCorrS` is the exact correction of a teleportation through the selected module with all
correction bits loaded by split loads, and `RecordsAre.teleportSelectedS` is Eq. (159) in this
form: every record has amplitude `2^{-m}`, independently of the label.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m Lz Lh : ℕ}

/-! ### Low and high parts of a split label -/

/-- The low part of a split label value. -/
def loB (x : Bits (Fin (Lz + Lh))) : Bits (Fin Lz) := x ∘ Fin.castAdd Lh

/-- The high part of a split label value. -/
def hiB (x : Bits (Fin (Lz + Lh))) : Bits (Fin Lh) := x ∘ Fin.natAdd Lz

@[simp] lemma loB_append (c : Bits (Fin Lz)) (a : Bits (Fin Lh)) : loB (Fin.append c a) = c := by
  funext i; simp [loB]

@[simp] lemma hiB_append (c : Bits (Fin Lz)) (a : Bits (Fin Lh)) : hiB (Fin.append c a) = a := by
  funext i; simp [hiB]

lemma append_loB_hiB (x : Bits (Fin (Lz + Lh))) : Fin.append (loB x) (hiB x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [loB, hiB]

/-- The indicators of both parts hold their one-hot encodings and the scratch is clean. -/
def GoodLd (lab : Fin (Lz + Lh) → ι) (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (z : Bits ι) : Prop :=
  (∀ c, z (ez c) = decide (loB (z ∘ lab) = c)) ∧ (∀ a, z (eh a) = decide (hiB (z ∘ lab) = a)) ∧
    z s = false

/-- Good inputs of a split-loaded correction: good indicators and a clean load wire. -/
def GoodSp (lab : Fin (Lz + Lh) → ι) (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι)
    (s t : ι) (z : Bits ι) : Prop :=
  GoodLd lab ez eh s z ∧ z t = false

/-! ### The split load -/

namespace Circ

/-- One low value of the split load: candidate into `s`, Toffoli into `t`, erase. -/
def sloadOne (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) (c : Bits (Fin Lz)) : List (Gate ι) :=
  parityLoad eh (fun a => f (Fin.append c a)) s ++ [Gate.toffoli (ez c) s t] ++
    parityLoad eh (fun a => f (Fin.append c a)) s

/-- **The split load** `t ⊕= f(x)`. -/
def sload (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) : List (Gate ι) :=
  (allBits Lz).flatMap (sloadOne ez eh s f t)

lemma sload_classical (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) : ∀ g ∈ sload ez eh s f t, Classical g := by
  intro g hg
  simp only [sload, sloadOne, List.mem_flatMap, List.mem_append, List.mem_singleton] at hg
  obtain ⟨c, -, (hg | rfl) | hg⟩ := hg
  · exact parityLoad_classical _ _ _ g hg
  · trivial
  · exact parityLoad_classical _ _ _ g hg

lemma cost_sloadOne (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) (c : Bits (Fin Lz)) :
    ((sloadOne ez eh s f t c).map Gate.cost).sum = 1 := by
  simp only [sloadOne, List.map_append, List.sum_append, cost_parityLoad]
  rfl

/-- The split load uses `2^{Lz}` Toffoli gates. -/
lemma cost_sload (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) :
    ((sload ez eh s f t).map Gate.cost).sum = 2 ^ Lz := by
  unfold sload
  rw [sum_map_flatMap]
  simp only [cost_sloadOne, List.map_const', List.sum_replicate, length_allBits, smul_eq_mul,
    mul_one]

/-- Wires of the split load. -/
lemma sload_frame (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) :
    Frame (sload ez eh s f t) (fun w => (∃ c, ez c = w) ∨ (∃ a, eh a = w) ∨ w = s ∨ w = t) := by
  intro g hg w hw
  simp only [sload, sloadOne, parityLoad, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton] at hg
  obtain ⟨c, -, (⟨a, -, rfl⟩ | rfl) | ⟨a, -, rfl⟩⟩ := hg <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases hw with rfl | rfl | rfl
    · exact Or.inl ⟨c, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rcases hw with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Wire hypotheses of a split load. -/
structure SLWires (lab : Fin (Lz + Lh) → ι) (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι)
    (s t : ι) : Prop where
  hst : s ≠ t
  hzs : ∀ c, ez c ≠ s
  hzt : ∀ c, ez c ≠ t
  hhs : ∀ a, eh a ≠ s
  hht : ∀ a, eh a ≠ t
  hls : ∀ i, lab i ≠ s
  hlt : ∀ i, lab i ≠ t

/-- One low value of the split load on a good input. -/
lemma listFn_sloadOne {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι}
    {eh : Bits (Fin Lh) → ι} {s t : ι} (W : SLWires lab ez eh s t)
    (f : Bits (Fin (Lz + Lh)) → Bool) (c : Bits (Fin Lz)) (z : Bits ι)
    (hz : GoodLd lab ez eh s z) :
    listFn (sloadOne ez eh s f t c) z =
      Function.update z t (xor (z t) (z (ez c) && f (Fin.append c (hiB (z ∘ lab))))) := by
  have hlabH : ∀ y : Bits ι, (∀ i, y (lab i) = z (lab i)) →
      (∀ a, y (eh a) = z (eh a)) → ∀ a, y (eh a) = decide (y ∘ (lab ∘ Fin.natAdd Lz) = a) := by
    intro y hl he a
    rw [he a, hz.2.1 a]
    congr 1
    apply propext
    constructor <;> intro h <;> rw [← h] <;> funext i <;> simp [hiB, hl]
  set g := fun a => f (Fin.append c a) with hg
  -- first load
  have h1 := listFn_parityLoad (lab ∘ Fin.natAdd Lz) eh g s W.hhs z
    (hlabH z (fun _ => rfl) (fun _ => rfl))
  set z1 := listFn (parityLoad eh g s) z with hz1
  have hz1s : z1 s = g (hiB (z ∘ lab)) := by
    rw [h1, Function.update_self, hz.2.2, Bool.false_xor]; rfl
  have hz1o : ∀ v, v ≠ s → z1 v = z v := fun v hv => by rw [h1, Function.update_of_ne hv]
  -- the Toffoli
  set z2 := (Gate.toffoli (ez c) s t).fn z1 with hz2
  have hz2e : z2 = Function.update z1 t (xor (z1 t) (z1 (ez c) && z1 s)) := by
    simp only [hz2, Gate.fn, tofFun, if_neg (not_or.2 ⟨W.hzt c, W.hst⟩)]
  have hz2o : ∀ v, v ≠ t → z2 v = z1 v := fun v hv => by rw [hz2e, Function.update_of_ne hv]
  -- second load
  have h3 := listFn_parityLoad (lab ∘ Fin.natAdd Lz) eh g s W.hhs z2
    (hlabH z2 (fun i => by rw [hz2o _ (W.hlt i), hz1o _ (W.hls i)])
      (fun a => by rw [hz2o _ (W.hht a), hz1o _ (W.hhs a)]))
  have hlab2 : z2 ∘ (lab ∘ Fin.natAdd Lz) = hiB (z ∘ lab) := by
    funext i
    simp only [Function.comp_apply, hiB]
    rw [hz2o _ (W.hlt _), hz1o _ (W.hls _)]
  simp only [sloadOne, listFn_append, Function.comp_apply, listFn_cons, listFn_nil,
    Function.id_comp]
  rw [← hz1, ← hz2, h3, hlab2]
  have hs2 : z2 s = g (hiB (z ∘ lab)) := by rw [hz2o _ W.hst, hz1s]
  rw [hs2, Bool.xor_self]
  funext v
  by_cases hvs : v = s
  · subst hvs
    rw [Function.update_self, Function.update_of_ne W.hst, hz.2.2]
  · rw [Function.update_of_ne hvs]
    by_cases hvt : v = t
    · subst hvt
      rw [hz2e, Function.update_self, Function.update_self, hz1o _ (Ne.symm W.hst),
        hz1o _ (W.hzs c), hz1s]
    · rw [hz2o _ hvt, hz1o _ hvs, Function.update_of_ne hvt]

lemma goodLd_update_t {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι}
    {eh : Bits (Fin Lh) → ι} {s t : ι} (W : SLWires lab ez eh s t) (z : Bits ι) (b : Bool)
    (hz : GoodLd lab ez eh s z) : GoodLd lab ez eh s (Function.update z t b) := by
  have hl : Function.update z t b ∘ lab = z ∘ lab := by
    funext i; simp only [Function.comp_apply]; rw [Function.update_of_ne (W.hlt i)]
  refine ⟨fun c => ?_, fun a => ?_, ?_⟩
  · rw [Function.update_of_ne (W.hzt c), hl, hz.1 c]
  · rw [Function.update_of_ne (W.hht a), hl, hz.2.1 a]
  · rw [Function.update_of_ne W.hst, hz.2.2]

lemma listFn_sload_list {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι}
    {eh : Bits (Fin Lh) → ι} {s t : ι} (W : SLWires lab ez eh s t)
    (f : Bits (Fin (Lz + Lh)) → Bool) (l : List (Bits (Fin Lz))) (hl : l.Nodup) (z : Bits ι)
    (hz : GoodLd lab ez eh s z) :
    listFn (l.flatMap (sloadOne ez eh s f t)) z =
      Function.update z t (xor (z t) (decide (loB (z ∘ lab) ∈ l) && f (z ∘ lab))) := by
  induction l generalizing z with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, listFn_append, Function.comp_apply, listFn_sloadOne W f c z hz]
    have hz' := goodLd_update_t W z
      (xor (z t) (z (ez c) && f (Fin.append c (hiB (z ∘ lab))))) hz
    rw [ih (List.nodup_cons.1 hl).2 _ hz']
    have hl' : Function.update z t (xor (z t) (z (ez c) && f (Fin.append c (hiB (z ∘ lab))))) ∘
        lab = z ∘ lab := by
      funext i; simp only [Function.comp_apply]; rw [Function.update_of_ne (W.hlt i)]
    rw [hl', Function.update_self, Function.update_idem, hz.1 c]
    congr 1
    by_cases hc : loB (z ∘ lab) = c
    · subst hc
      have hn : loB (z ∘ lab) ∉ l := (List.nodup_cons.1 hl).1
      simp [hn, append_loB_hiB]
    · simp [hc]

/-- **The split load.** On a good input it XORs `f(x)` into `t` and changes nothing else. -/
lemma listFn_sload {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι}
    {eh : Bits (Fin Lh) → ι} {s t : ι} (W : SLWires lab ez eh s t)
    (f : Bits (Fin (Lz + Lh)) → Bool) (z : Bits ι) (hz : GoodLd lab ez eh s z) :
    listFn (sload ez eh s f t) z = Function.update z t (xor (z t) (f (z ∘ lab))) := by
  unfold sload
  rw [listFn_sload_list W f _ (nodup_allBits Lz) z hz]
  simp [mem_allBits]

/-- A split-load–diagonal–unload block. -/
def sloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) (mid : List (Gate ι)) : List (Gate ι) :=
  sload ez eh s f t ++ mid ++ (sload ez eh s f t).reverse

lemma listOp_sloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) {mid : List (Gate ι)} (hmid : Diag mid) :
    listOp (sloadBlock ez eh s f t mid) =
      mono id fun z => listPh mid (listFn (sload ez eh s f t) z) :=
  listOp_compute_phase_uncompute _ _ (sload_classical ez eh s f t) hmid

lemma listFn_sloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) {mid : List (Gate ι)} (hmid : Diag mid) :
    listFn (sloadBlock ez eh s f t mid) = id := by
  unfold sloadBlock
  rw [listFn_append, listFn_append, listFn_diag hmid, Function.id_comp, listFn_reverse_comp]

lemma cost_sloadBlock (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s : ι)
    (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) (mid : List (Gate ι)) :
    ((sloadBlock ez eh s f t mid).map Gate.cost).sum = 2 * 2 ^ Lz + (mid.map Gate.cost).sum := by
  simp only [sloadBlock, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    cost_sload]
  ring

/-- The exact correction for outcome `(u, v)` of a teleportation through the selected module,
with all correction bits loaded by split loads. -/
noncomputable def selCorrS (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s t : ι)
    (o : Fin m → ι) (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) : List (Gate ι) :=
  ((List.finRange m).flatMap fun k =>
      sloadBlock ez eh s (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t [Gate.cz t (o k)]) ++
    xReg o u ++ zReg o v ++ sloadBlock ez eh s (fun x => decide (zquad (Q x) u = 1)) t [Gate.z t]

lemma cost_selCorrS (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι) (s t : ι)
    (o : Fin m → ι) (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) :
    ((selCorrS ez eh s t o Q u v).map Gate.cost).sum = (m + 1) * (2 * 2 ^ Lz) := by
  have hx : ((xReg o u).map Gate.cost).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    simp only [xReg, List.mem_map, List.mem_filter] at hg
    obtain ⟨k, -, rfl⟩ := hg
    rfl
  have hz : ((zReg o v).map Gate.cost).sum = 0 := by
    apply List.sum_eq_zero
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    simp only [zReg, List.mem_map, List.mem_filter] at hg
    obtain ⟨k, -, rfl⟩ := hg
    rfl
  simp only [selCorrS, List.map_append, List.sum_append, hx, hz, cost_sloadBlock, sum_map_flatMap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.cost, add_zero]
  rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

end Circ

/-! ### The correction on good inputs -/

section Correction

variable {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι} {eh : Bits (Fin Lh) → ι}
  {s t : ι} {o : Fin m → ι}

lemma listFn_selCorrS (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) (ho : Function.Injective o) (z : Bits ι) :
    Circ.listFn (Circ.selCorrS ez eh s t o Q u v) z = regSet o (bxor (z ∘ o) u) z := by
  have hdiag1 : ∀ k : Fin m, Circ.Diag [Gate.cz t (o k)] := fun k g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have hdiag2 : Circ.Diag [Gate.z t] := fun g hg => by simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have hZ : ∀ (l : List (Fin m)), Circ.listFn (l.flatMap fun k =>
      Circ.sloadBlock ez eh s (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t
        [Gate.cz t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listFn_append, ih, Circ.listFn_sloadBlock _ _ _ _ _ (hdiag1 k)]
      rfl
  unfold Circ.selCorrS
  simp only [Circ.listFn_append, hZ, Circ.listFn_sloadBlock _ _ _ _ _ hdiag2,
    Circ.listFn_diag (Circ.zReg_diag o v), Function.comp_apply, id]
  exact Circ.listFn_xReg ho u z

lemma listPh_sloadBlock_cz (W : Circ.SLWires lab ez eh s t) (f : Bits (Fin (Lz + Lh)) → Bool)
    (w : ι) (hwt : w ≠ t) (z : Bits ι) (hz : GoodSp lab ez eh s t z) :
    Circ.listPh (Circ.sloadBlock ez eh s f t [Gate.cz t w]) z =
      sgn (bv (f (z ∘ lab)) * bv (z w)) := by
  have hdiag : Circ.Diag [Gate.cz t w] := fun g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have h := Circ.listOp_sloadBlock ez eh s f t hdiag
  rw [Circ.listOp_eq_mono _ (fun g hg => ?_), Circ.listFn_sloadBlock _ _ _ _ _ hdiag] at h
  · have h' := congrFun (congrFun h z) z
    simp only [mono_apply, id, if_true] at h'
    rw [h', Circ.listFn_sload W f z hz.1]
    simp only [Circ.listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, Circ.czPhase_eq,
      Function.update_self, Function.update_of_ne hwt, hz.2, Bool.false_xor]
  · simp only [Circ.sloadBlock, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with (hg | rfl) | hg
    · exact (Circ.sload_classical _ _ _ _ _ g hg).isH
    · rfl
    · exact (Circ.sload_classical _ _ _ _ _ g hg).isH

lemma listPh_sloadBlock_z (W : Circ.SLWires lab ez eh s t) (f : Bits (Fin (Lz + Lh)) → Bool)
    (z : Bits ι) (hz : GoodSp lab ez eh s t z) :
    Circ.listPh (Circ.sloadBlock ez eh s f t [Gate.z t]) z = sgn (bv (f (z ∘ lab))) := by
  have hdiag : Circ.Diag [Gate.z t] := fun g hg => by simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have h := Circ.listOp_sloadBlock ez eh s f t hdiag
  rw [Circ.listOp_eq_mono _ (fun g hg => ?_), Circ.listFn_sloadBlock _ _ _ _ _ hdiag] at h
  · have h' := congrFun (congrFun h z) z
    simp only [mono_apply, id, if_true] at h'
    rw [h', Circ.listFn_sload W f z hz.1]
    simp only [Circ.listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, Circ.phaseOn_neg_one,
      Function.update_self, hz.2, Bool.false_xor]
  · simp only [Circ.sloadBlock, List.mem_append, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with (hg | rfl) | hg
    · exact (Circ.sload_classical _ _ _ _ _ g hg).isH
    · rfl
    · exact (Circ.sload_classical _ _ _ _ _ g hg).isH

/-- Good inputs stay good when registers disjoint from the loader's wires are set. -/
lemma goodSp_regSet {n : ℕ} {r : Fin n → ι} (hlr : ∀ i k, lab i ≠ r k)
    (hzr : ∀ c k, ez c ≠ r k) (hhr : ∀ a k, eh a ≠ r k) (hsr : ∀ k, s ≠ r k)
    (htr : ∀ k, t ≠ r k) (y : Bits (Fin n)) (z : Bits ι) (hz : GoodSp lab ez eh s t z) :
    GoodSp lab ez eh s t (regSet r y z) := by
  have hl : regSet r y z ∘ lab = z ∘ lab := regSet_comp_lab_of_disjoint hlr y z
  refine ⟨⟨fun c => ?_, fun a => ?_, ?_⟩, ?_⟩
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hzr c k hk.symm), hz.1.1 c, hl]
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hhr a k hk.symm), hz.1.2.1 a,
      hl]
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact hsr k hk.symm)]; exact hz.1.2.2
  · rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact htr k hk.symm)]; exact hz.2

/-- The phase of the split-loaded correction along a good input. -/
lemma listPh_selCorrS (W : Circ.SLWires lab ez eh s t)
    (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m))
    (ho : Function.Injective o) (hot : ∀ k, o k ≠ t) (hos : ∀ k, o k ≠ s)
    (hoz : ∀ k c, o k ≠ ez c) (hoh : ∀ k a, o k ≠ eh a) (hol : ∀ k i, o k ≠ lab i)
    (z : Bits ι) (hz : GoodSp lab ez eh s t z) :
    Circ.listPh (Circ.selCorrS ez eh s t o Q u v) z =
      sgn (zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (z ∘ o)) *
        sgn (zdot v (bxor (z ∘ o) u)) * sgn (zquad (Q (z ∘ lab)) u) := by
  have hdiag1 : ∀ k : Fin m, Circ.Diag [Gate.cz t (o k)] := fun k g hg => by
    simp at hg; subst hg; exact ⟨rfl, rfl⟩
  have hZ : ∀ (l : List (Fin m)) (y : Bits ι), GoodSp lab ez eh s t y →
      Circ.listPh (l.flatMap fun k =>
        Circ.sloadBlock ez eh s (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t
          [Gate.cz t (o k)]) y =
        sgn ((l.map fun k => bv (matVecBits (Q (y ∘ lab) + (Q (y ∘ lab))ᵀ) u k) *
          bv (y (o k))).sum) := by
    intro l y hy
    induction l with
    | nil => simp [Circ.listPh]
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listPh_append,
        Circ.listFn_sloadBlock _ _ _ _ _ (hdiag1 k), id, ih,
        listPh_sloadBlock_cz W _ _ (hot k) y hy, List.map_cons, List.sum_cons, sgn_add]
      ring
  have hZfn : ∀ (l : List (Fin m)), Circ.listFn (l.flatMap fun k =>
      Circ.sloadBlock ez eh s (fun x => matVecBits (Q x + (Q x)ᵀ) u k) t
        [Gate.cz t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, Circ.listFn_append, ih, Circ.listFn_sloadBlock _ _ _ _ _ (hdiag1 k)]
      rfl
  set y := regSet o (bxor (z ∘ o) u) z with hy
  have hyl : y ∘ lab = z ∘ lab := regSet_comp_lab_of_disjoint (fun i k h => hol k i h.symm) _ _
  have hygood : GoodSp lab ez eh s t y :=
    goodSp_regSet (fun i k h => hol k i h.symm) (fun c k h => hoz k c h.symm)
      (fun a k h => hoh k a h.symm) (fun k h => hos k h.symm) (fun k h => hot k h.symm) _ _ hz
  have hyo : y ∘ o = bxor (z ∘ o) u := regSet_comp ho _ _
  unfold Circ.selCorrS
  rw [Circ.listPh_append, Circ.listPh_append, Circ.listPh_append]
  simp only [Circ.listFn_append, hZfn, Function.comp_apply, id]
  rw [Circ.listFn_xReg ho u z, ← hy, Circ.listFn_diag (Circ.zReg_diag o v), id,
    listPh_sloadBlock_z W _ y hygood, hyl, hZ _ z hz, listPh_zReg,
    Circ.listPh_classical _ (Circ.xReg_classical o u), hyo, bv_decide_eq_one]
  have hsum : ((List.finRange m).map fun k =>
      bv (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u k) * bv (z (o k))).sum =
      zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (z ∘ o) := by
    unfold zdot
    rw [Fin.sum_univ_def]
    rfl
  rw [hsum]
  ring

end Correction

/-! ### Teleportation through the selected module with split-loaded corrections -/

/-- Wire assumptions for a teleportation with split-loaded corrections. -/
structure SelTeleWiresS (a r o : Fin m → ι) (lab : Fin (Lz + Lh) → ι) (ez : Bits (Fin Lz) → ι)
    (eh : Bits (Fin Lh) → ι) (s t : ι) : Prop where
  sl : Circ.SLWires lab ez eh s t
  ha : Function.Injective a
  hr : Function.Injective r
  ho : Function.Injective o
  har : ∀ i j, a i ≠ r j
  hao : ∀ i j, a i ≠ o j
  hro : ∀ i j, r i ≠ o j
  hla : ∀ i k, lab i ≠ a k
  hlr : ∀ i k, lab i ≠ r k
  hlo : ∀ i k, lab i ≠ o k
  hza : ∀ c k, ez c ≠ a k
  hzr : ∀ c k, ez c ≠ r k
  hzo : ∀ c k, ez c ≠ o k
  hea : ∀ x k, eh x ≠ a k
  her : ∀ x k, eh x ≠ r k
  heo : ∀ x k, eh x ≠ o k
  hsa : ∀ k, s ≠ a k
  hsr : ∀ k, s ≠ r k
  hso : ∀ k, s ≠ o k
  hta : ∀ k, t ≠ a k
  htr : ∀ k, t ≠ r k
  hto : ∀ k, t ≠ o k

section Tele

variable {a r o : Fin m → ι} {lab : Fin (Lz + Lh) → ι} {ez : Bits (Fin Lz) → ι}
  {eh : Bits (Fin Lh) → ι} {s t : ι}

lemma selCorrS_noH (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) : Circ.NoH (Circ.selCorrS ez eh s t o Q u v) := by
  intro g hg
  simp only [Circ.selCorrS, Circ.sloadBlock, List.mem_append, List.mem_flatMap, List.mem_reverse,
    List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (((⟨k, _, ((hg | rfl) | hg)⟩ | hg) | hg) | ((hg | rfl) | hg))
  · exact (Circ.sload_classical _ _ _ _ _ g hg).isH
  · rfl
  · exact (Circ.sload_classical _ _ _ _ _ g hg).isH
  · exact (Circ.xReg_classical o _ g hg).isH
  · exact (Circ.zReg_diag o _ g hg).1
  · exact (Circ.sload_classical _ _ _ _ _ g hg).isH
  · rfl
  · exact (Circ.sload_classical _ _ _ _ _ g hg).isH

/-- The exact split-loaded correction. -/
lemma selCorrS_exact (W : SelTeleWiresS a r o lab ez eh s t)
    (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*}
    (E : Matrix (Bits ι) K ℂ) (hE : ∀ z k, E z k ≠ 0 → GoodSp lab ez eh s t z)
    (u v : Bits (Fin m)) :
    Circ.listOp (Circ.selCorrS ez eh s t o Q u v) * selQ lab o Q * moveXZ a o u v * E =
      selQ lab o Q * moveXZ a o bzero bzero * E := by
  rw [Circ.listOp_eq_mono _ (selCorrS_noH Q u v)]
  unfold selQ moveXZ
  rw [mono_mul_mono, mono_mul_mono, mono_mul_mono]
  apply mono_mul_congr_supp
  intro z k hzk
  have hz := hE z k hzk
  set y := regSet o (bxor (z ∘ a) u) (regSet a bzero z) with hy
  have hyl : y ∘ lab = z ∘ lab := by
    rw [hy, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla]
  have hyo : y ∘ o = bxor (z ∘ a) u := regSet_comp W.ho _ _
  have hyg : GoodSp lab ez eh s t y :=
    goodSp_regSet W.hlo W.hzo W.heo W.hso W.hto _ _
      (goodSp_regSet W.hla W.hza W.hea W.hsa W.hta _ _ hz)
  constructor
  · simp only [Function.comp_apply, id]
    rw [listFn_selCorrS Q u v W.ho, ← hy, hyo, bxor_bxor_cancel, hy, regSet_regSet,
      bxor_zero_right]
  · simp only [Function.comp_apply, id]
    rw [listPh_selCorrS W.sl Q u v W.ho (fun k h => W.hto k h.symm)
      (fun k h => W.hso k h.symm) (fun k c h => W.hzo c k h.symm)
      (fun k x h => W.heo x k h.symm) (fun k i h => W.hlo i k h.symm) y hyg, hyl, hyo,
      bxor_bxor_cancel]
    set y0 := regSet o (bxor (z ∘ a) bzero) (regSet a bzero z) with hy0
    have hy0l : y0 ∘ lab = z ∘ lab := by
      rw [hy0, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla]
    have hy0o : y0 ∘ o = z ∘ a := by rw [hy0, regSet_comp W.ho, bxor_zero_right]
    rw [hy0l, hy0o, zdot_zero_left, sgn_zero, mul_one]
    have hp := zquad_bxor (Q (z ∘ lab)) (bxor (z ∘ a) u) u
    rw [bxor_bxor_cancel] at hp
    rw [hp, sgn_add, sgn_add]
    have h2 := sgn_mul_self (zdot v (z ∘ a))
    linear_combination (sgn (zquad (Q (z ∘ lab)) (bxor (z ∘ a) u)) * sgn (zquad (Q (z ∘ lab)) u) *
      sgn (zdot (matVecBits (Q (z ∘ lab) + (Q (z ∘ lab))ᵀ) u) (bxor (z ∘ a) u))) * h2

/-- **Section 6.2 (selected form, split-loaded corrections).** Teleporting the register `a`
through the resource of the selected module `Σ_x |x⟩⟨x| ⊗ D_{Q_x}`, with exact corrections
loaded by split loads, applies the selected module to `a`; all `2^{2m}` records have amplitude
`2^{-m}`. -/
theorem RecordsAre.teleportSelectedS (W : SelTeleWiresS a r o lab ez eh s t)
    (Q : Bits (Fin (Lz + Lh)) → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ} (hE : zeroProj r o * E = E)
    (hgood : ∀ z k, E z k ≠ 0 → GoodSp lab ez eh s t z) :
    RecordsAre (Circ.teleport a r o (Circ.selCorrS ez eh s t o Q))
      (selQ lab o Q * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (selQ lab a Q * E) 1 (teleWeights m) := by
  have hcomm : ∀ u v, bellOp a r u v * selQ lab o Q = selQ lab o Q * bellOp a r u v := by
    intro u v
    unfold bellOp selQ
    rw [mono_mul_mono, mono_mul_mono]
    apply mono_congr
    · intro z
      simp only [id, Function.comp_apply]
      rw [regSet_comp_lab_of_disjoint W.hlr, regSet_comp_lab_of_disjoint W.hla,
        regSet_comp_of_disjoint W.hro, regSet_comp_of_disjoint W.hao]
      ring
    · intro _ _; rfl
  have hmove : Circ.listOp (Circ.moveReg o a) * selQ lab o Q * moveXZ a o bzero bzero * E =
      selQ lab a Q * E := by
    have hoE : oZero o * E = E := by
      rw [← hE, ← Matrix.mul_assoc, oZero_mul_zeroProj]
    rw [listOp_moveReg W.ha W.ho W.hao, moveXZ_zero_eq]
    unfold selQ
    rw [mono_mul_mono, mono_mul_mono]
    conv_lhs => rw [← hoE]
    conv_rhs => rw [← hoE]
    unfold oZero
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mono_mul_mono, mono_mul_mono]
    congr 1
    apply mono_congr
    · intro z
      simp only [Function.comp_apply, id, mul_one]
      by_cases hz : z ∘ o = bzero
      · rw [if_pos hz, regSet_comp_lab_of_disjoint W.hlo, regSet_comp_lab_of_disjoint W.hla,
          regSet_comp W.ho]
        ring
      · rw [if_neg hz]; simp
    · intro z hz
      have hzo : z ∘ o = bzero := by
        by_contra h; simp [h] at hz
      simp only [Function.comp_apply, id]
      exact moveBack_apply W.ha W.ho W.hao z (z ∘ a) hzo |>.trans (regSet_self W.ha z)
  have h := RecordsAre.teleport' W.ha W.hr W.ho W.har W.hao W.hro
    (corr := Circ.selCorrS ez eh s t o Q) (selQ lab o Q) hE hcomm
    (fun u v => selCorrS_exact W Q E hgood u v)
  apply h.congr_out
  rw [Matrix.mul_one, Matrix.mul_one, hmove]

end Tele

end Graded
