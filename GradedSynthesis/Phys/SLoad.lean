import GradedSynthesis.Phys.Word
import GradedSynthesis.Semantics.SplitLoad

/-!
# Split multi-loads at the node's own reads

Split loads are used by the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md).

`smload inp fs`: the input register `inp` of `mz + mh` wires is split into its low part (the
first `mz` wires) and its high part. Both parts are decoded **separately** (`2^{mz} + 2^{mh}`
indicator wires), every Boolean function `fs k` of the input is loaded into the load wire `k` by
a split load (`Circ.sload`, `2^{mz}` Toffolis), and the decoders are undone. On clean ancillas it
leaves exactly `fs k (y ∘ inp)` on the load wires and never changes the persistent wires
(`smload_clean`, `smload_persistent`): the same specification as the multi-load `mload`, at cost
`2 (2^{mz} - 1) + 2 (2^{mh} - 1) + |K| 2^{mz}` instead of `2 (2^{mz + mh} - 1)`.

`smloadI`, `LFree.condTS` and `LFree.wordS` are the split versions of `mloadI`, `LFree.condT`
and `LFree.word` (label-selected words whose label has an undecoded part).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048

namespace Graded

namespace Node

section SLoad

variable {P K : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] {mz mh : ℕ}

/-- Scratch wires of a split multi-load: low and high indicators and one scratch wire. -/
abbrev SW (mz mh : ℕ) := (Bits (Fin mz) ⊕ Bits (Fin mh)) ⊕ Unit

/-- Low-part indicator wires. -/
def indZW (P K : Type) (mz mh : ℕ) (c : Bits (Fin mz)) : P ⊕ (K ⊕ SW mz mh) :=
  .inr (.inr (.inl (.inl c)))

/-- High-part indicator wires. -/
def indHW (P K : Type) (mz mh : ℕ) (a : Bits (Fin mh)) : P ⊕ (K ⊕ SW mz mh) :=
  .inr (.inr (.inl (.inr a)))

/-- The scratch wire. -/
def scWS (P K : Type) (mz mh : ℕ) : P ⊕ (K ⊕ SW mz mh) := .inr (.inr (.inr ()))

/-- Load wire `k`. -/
def ldWS (P : Type) (mz mh : ℕ) (k : K) : P ⊕ (K ⊕ SW mz mh) := .inr (.inl k)

/-- Input wires. -/
def adrWS (inp : Fin (mz + mh) → P) (i : Fin (mz + mh)) : P ⊕ (K ⊕ SW mz mh) := .inl (inp i)

/-- The two decoders. -/
noncomputable def sdec (inp : Fin (mz + mh) → P) : List (Gate (P ⊕ (K ⊕ SW mz mh))) :=
  Circ.decoder mh (adrWS inp ∘ Fin.natAdd mz) (indHW P K mz mh) ++
    Circ.decoder mz (adrWS inp ∘ Fin.castAdd mh) (indZW P K mz mh)

/-- The split loads of all functions. -/
noncomputable def sloadsL (fs : K → Bits (Fin (mz + mh)) → Bool) :
    List (Gate (P ⊕ (K ⊕ SW mz mh))) :=
  (Finset.univ.toList : List K).flatMap fun k =>
    Circ.sload (indZW P K mz mh) (indHW P K mz mh) (scWS P K mz mh) (fs k) (ldWS P mz mh k)

/-- **The split multi-load.** -/
noncomputable def smload (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool) :
    List (Gate (P ⊕ (K ⊕ SW mz mh))) :=
  sdec inp ++ sloadsL fs ++ (sdec inp).reverse

lemma indZW_injective : Function.Injective (indZW P K mz mh) := by
  intro a b h; simpa [indZW] using h

lemma indHW_injective : Function.Injective (indHW P K mz mh) := by
  intro a b h; simpa [indHW] using h

lemma sdec_classical (inp : Fin (mz + mh) → P) :
    ∀ g ∈ sdec (K := K) inp, Circ.Classical g := by
  intro g hg
  simp only [sdec, List.mem_append] at hg
  rcases hg with hg | hg <;> exact Circ.decoder_classical _ _ _ g hg

lemma sloadsL_classical (fs : K → Bits (Fin (mz + mh)) → Bool) :
    ∀ g ∈ sloadsL (P := P) fs, Circ.Classical g := by
  intro g hg
  simp only [sloadsL, List.mem_flatMap] at hg
  obtain ⟨k, -, hg⟩ := hg
  exact Circ.sload_classical _ _ _ _ _ g hg

lemma smload_classical (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool) :
    ∀ g ∈ smload inp fs, Circ.Classical g := by
  intro g hg
  simp only [smload, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact sdec_classical inp g hg
  · exact sloadsL_classical fs g hg
  · exact sdec_classical inp g hg

lemma sdec_targets (inp : Fin (mz + mh) → P) :
    ∀ g ∈ sdec (K := K) inp, ∀ v ∈ g.targets,
      (∃ c, v = indZW P K mz mh c) ∨ ∃ a, v = indHW P K mz mh a := by
  intro g hg v hv
  simp only [sdec, List.mem_append] at hg
  rcases hg with hg | hg
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact Or.inr ⟨a, rfl⟩
  · obtain ⟨c, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv
    exact Or.inl ⟨c, rfl⟩

lemma sload_targets {ι : Type*} [DecidableEq ι] {Lz Lh : ℕ} (ez : Bits (Fin Lz) → ι)
    (eh : Bits (Fin Lh) → ι) (s : ι) (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) :
    ∀ g ∈ Circ.sload ez eh s f t, ∀ v ∈ g.targets, v = s ∨ v = t := by
  intro g hg v hv
  simp only [Circ.sload, Circ.sloadOne, Circ.parityLoad, List.mem_flatMap, List.mem_append,
    List.mem_map, List.mem_singleton] at hg
  obtain ⟨c, -, (⟨a, -, rfl⟩ | rfl) | ⟨a, -, rfl⟩⟩ := hg <;>
    simp only [Gate.targets, List.mem_singleton] at hv
  · exact Or.inl hv
  · exact Or.inr hv
  · exact Or.inl hv

lemma smload_targets (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool) :
    ∀ g ∈ smload inp fs, ∀ v ∈ g.targets, ∃ q, v = Sum.inr q := by
  intro g hg v hv
  simp only [smload, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · rcases sdec_targets inp g hg v hv with ⟨c, rfl⟩ | ⟨a, rfl⟩ <;> exact ⟨_, rfl⟩
  · simp only [sloadsL, List.mem_flatMap] at hg
    obtain ⟨k, -, hg⟩ := hg
    rcases sload_targets _ _ _ _ _ g hg v hv with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases sdec_targets inp g hg v hv with ⟨c, rfl⟩ | ⟨a, rfl⟩ <;> exact ⟨_, rfl⟩

/-- The split multi-load never changes the persistent wires. -/
lemma smload_persistent (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool)
    (z : Bits (P ⊕ (K ⊕ SW mz mh))) (v : P) :
    Circ.listFn (smload inp fs) z (.inl v) = z (.inl v) := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  obtain ⟨q, hq⟩ := smload_targets inp fs g hg _ hv
  cases hq

lemma slw (inp : Fin (mz + mh) → P) (k : K) :
    Circ.SLWires (adrWS (K := K) inp) (indZW P K mz mh) (indHW P K mz mh) (scWS P K mz mh)
      (ldWS P mz mh k) where
  hst := by simp [scWS, ldWS]
  hzs := fun _ => by simp [scWS, indZW]
  hzt := fun _ => by simp [ldWS, indZW]
  hhs := fun _ => by simp [scWS, indHW]
  hht := fun _ => by simp [ldWS, indHW]
  hls := fun _ => by simp [scWS, adrWS]
  hlt := fun _ => by simp [ldWS, adrWS]

/-- The split loads, one after the other, on a good input. -/
lemma listFn_sloadsL_list (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool)
    (l : List K) (hl : l.Nodup) (z : Bits (P ⊕ (K ⊕ SW mz mh)))
    (hz : GoodLd (adrWS inp) (indZW P K mz mh) (indHW P K mz mh) (scWS P K mz mh) z) :
    (∀ k ∈ l, Circ.listFn (l.flatMap fun k => Circ.sload (indZW P K mz mh) (indHW P K mz mh)
        (scWS P K mz mh) (fs k) (ldWS P mz mh k)) z (ldWS P mz mh k) =
      xor (z (ldWS P mz mh k)) (fs k (z ∘ adrWS inp))) ∧
    ∀ v, (∀ k ∈ l, v ≠ ldWS P mz mh k) →
      Circ.listFn (l.flatMap fun k => Circ.sload (indZW P K mz mh) (indHW P K mz mh)
        (scWS P K mz mh) (fs k) (ldWS P mz mh k)) z v = z v := by
  induction l generalizing z with
  | nil => simp
  | cons k l ih =>
    have hkl : k ∉ l := (List.nodup_cons.1 hl).1
    rw [List.flatMap_cons, Circ.listFn_append, Function.comp_apply,
      Circ.listFn_sload (slw inp k) (fs k) z hz]
    set z' := Function.update z (ldWS P mz mh k) (xor (z (ldWS P mz mh k)) (fs k (z ∘ adrWS inp)))
      with hz'
    have hg' := Circ.goodLd_update_t (slw inp k) z
      (xor (z (ldWS P mz mh k)) (fs k (z ∘ adrWS inp))) hz
    have hlab : z' ∘ adrWS inp = z ∘ adrWS inp := by
      funext i; simp [hz', adrWS, ldWS]
    obtain ⟨ih1, ih2⟩ := ih (List.nodup_cons.1 hl).2 z' hg'
    refine ⟨fun k' hk' => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.1 hk' with rfl | hk'
      · rw [ih2 _ (fun k'' hk'' h => hkl (by simp [ldWS] at h; exact h ▸ hk'')), hz',
          Function.update_self]
      · rw [ih1 k' hk', hlab, hz', Function.update_of_ne]
        intro h; simp [ldWS] at h; exact hkl (h ▸ hk')
    · rw [ih2 v (fun k' hk' => hv k' (List.mem_cons_of_mem _ hk')), hz',
        Function.update_of_ne (hv k List.mem_cons_self)]

lemma frame_sdec (inp : Fin (mz + mh) → P) :
    Circ.Frame (sdec (K := K) inp) (fun w => (∃ i, adrWS inp i = w) ∨
      (∃ c, indZW P K mz mh c = w) ∨ ∃ a, indHW P K mz mh a = w) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_)
    ((Circ.decoder_frame _ _ _).mono ?_)
  · rintro w (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr ⟨a, rfl⟩)
  · rintro w (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨c, rfl⟩)

/-- **The split multi-load on clean ancillas.** -/
lemma smload_clean (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool)
    (y : Bits P) :
    Circ.listFn (smload inp fs) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (fun k => fs k (y ∘ inp)) fun _ => false) := by
  set z0 : Bits (P ⊕ (K ⊕ SW mz mh)) := Sum.elim y fun _ => false with hz0
  -- the two decoders
  have hdH := Circ.listFn_decoder mh (adrWS inp ∘ Fin.natAdd mz) (indHW P K mz mh)
    indHW_injective (fun i a => by simp [adrWS, indHW]) z0 (fun a => rfl)
  set z₁ := Circ.listFn (Circ.decoder mh (adrWS inp ∘ Fin.natAdd mz) (indHW P K mz mh)) z0
    with hz₁
  have hz₁Z : ∀ c, z₁ (indZW P K mz mh c) = false := fun c => by
    rw [hdH.2 _ (fun a h => by simp [indHW, indZW] at h)]; rfl
  have hdZ := Circ.listFn_decoder mz (adrWS inp ∘ Fin.castAdd mh) (indZW P K mz mh)
    indZW_injective (fun i a => by simp [adrWS, indZW]) z₁ hz₁Z
  set z1 := Circ.listFn (sdec (K := K) inp) z0 with hz1
  have hz1e : z1 = Circ.listFn (Circ.decoder mz (adrWS inp ∘ Fin.castAdd mh)
      (indZW P K mz mh)) z₁ := by
    rw [hz1, sdec, Circ.listFn_append, Function.comp_apply]
  have hz1oth : ∀ v, (∀ c, indZW P K mz mh c ≠ v) → (∀ a, indHW P K mz mh a ≠ v) →
      z1 v = z0 v := by
    intro v h1 h2
    rw [hz1e, hdZ.2 v h1, hdH.2 v h2]
  have hA1 : z₁ ∘ adrWS inp = z0 ∘ adrWS inp :=
    funext fun i => hdH.2 _ (fun a h => by simp [adrWS, indHW] at h)
  have hA2 : z1 ∘ adrWS inp = z₁ ∘ adrWS inp := by
    rw [hz1e]
    exact funext fun i => hdZ.2 _ (fun c h => by simp [adrWS, indZW] at h)
  have hgood : GoodLd (adrWS inp) (indZW P K mz mh) (indHW P K mz mh) (scWS P K mz mh) z1 := by
    refine ⟨fun c => ?_, fun a => ?_, ?_⟩
    · rw [hz1e, hdZ.1 c, ← hz1e, hA2]
      rfl
    · have h1 : z1 (indHW P K mz mh a) = z₁ (indHW P K mz mh a) := by
        rw [hz1e, hdZ.2 _ (fun c h => by simp [indHW, indZW] at h)]
      rw [h1, hdH.1 a, hA2, hA1]
      rfl
    · rw [hz1oth _ (fun c h => by simp [scWS, indZW] at h) (fun a h => by simp [scWS, indHW] at h)]
      rfl
  -- the loads
  obtain ⟨hl1, hl2⟩ := listFn_sloadsL_list inp fs (Finset.univ.toList : List K)
    (Finset.nodup_toList _) z1 hgood
  set z2 := Circ.listFn (sloadsL (P := P) fs) z1 with hz2
  have hz2l : ∀ k, z2 (ldWS P mz mh k) = fs k (y ∘ inp) := by
    intro k
    rw [hz2, sloadsL, hl1 k (Finset.mem_toList.2 (Finset.mem_univ k)),
      hz1oth _ (fun c h => by simp [ldWS, indZW] at h) (fun a h => by simp [ldWS, indHW] at h),
      hA2, hA1]
    show (false ^^ _) = _
    rw [Bool.false_xor]
    rfl
  have hz2o : ∀ v, (∀ k, v ≠ ldWS P mz mh k) → z2 v = z1 v := fun v hv =>
    hl2 v (fun k _ => hv k)
  -- the undecoding
  have hframe := frame_sdec (K := K) inp
  unfold smload
  rw [Circ.listFn_append, Circ.listFn_append, Function.comp_apply, Function.comp_apply, ← hz1,
    ← hz2]
  funext v
  by_cases hv : (∃ i, adrWS inp i = v) ∨ (∃ c, indZW P K mz mh c = v) ∨
      ∃ a, indHW P K mz mh a = v
  · rw [Circ.listFn_congr_of_frame hframe.reverse z2 z1 (fun w hw => hz2o w (fun k hk => by
        rcases hw with ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨a, rfl⟩ <;> simp [adrWS, indZW, indHW, ldWS] at hk))
        v hv, hz1, Circ.listFn_reverse_apply]
    rcases hv with ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  · rw [Circ.listFn_apply_of_frame hframe.reverse z2 v hv]
    rcases v with p | (k | ((c | a) | u))
    · rw [hz2o _ (fun k h => by simp [ldWS] at h),
        hz1oth _ (fun c h => by simp [indZW] at h) (fun a h => by simp [indHW] at h)]
      rfl
    · exact hz2l k
    · exact absurd (Or.inr (Or.inl ⟨c, rfl⟩)) hv
    · exact absurd (Or.inr (Or.inr ⟨a, rfl⟩)) hv
    · rw [hz2o _ (fun k h => by simp [ldWS] at h),
        hz1oth _ (fun c h => by simp [indZW] at h) (fun a h => by simp [indHW] at h)]
      rfl

lemma cost_sdec (inp : Fin (mz + mh) → P) :
    ((sdec (K := K) inp).map Gate.cost).sum = (2 ^ mh - 1) + (2 ^ mz - 1) := by
  simp only [sdec, List.map_append, List.sum_append, Circ.cost_decoder]

lemma cost_sloadsL (fs : K → Bits (Fin (mz + mh)) → Bool) :
    ((sloadsL (P := P) fs).map Gate.cost).sum = Fintype.card K * 2 ^ mz := by
  unfold sloadsL
  rw [Circ.sum_map_flatMap]
  simp only [Circ.cost_sload, List.map_const', List.sum_replicate, Finset.length_toList,
    Finset.card_univ, smul_eq_mul]

/-- The cost of a split multi-load. -/
lemma cost_smload (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool) :
    ((smload inp fs).map Gate.cost).sum =
      2 * ((2 ^ mh - 1) + (2 ^ mz - 1)) + Fintype.card K * 2 ^ mz := by
  unfold smload
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, cost_sloadsL,
    List.map_reverse, List.sum_reverse, cost_sdec]
  ring

/-! ### Split multi-loads with inputs indexed by finite types -/

/-- The split multi-load with inputs `inpZ` (undecoded part) and `inpH` (decoded part). -/
noncomputable def smloadI {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH]
    [DecidableEq IH] (inpZ : IZ → P) (inpH : IH → P) (fs : K → Bits (IZ ⊕ IH) → Bool) :
    List (Gate (P ⊕ (K ⊕ SW (Fintype.card IZ) (Fintype.card IH)))) :=
  smload (Fin.append (inpZ ∘ (Fintype.equivFin IZ).symm) (inpH ∘ (Fintype.equivFin IH).symm))
    (fun k b => fs k (Sum.elim (b ∘ Fin.castAdd _ ∘ Fintype.equivFin IZ)
      (b ∘ Fin.natAdd _ ∘ Fintype.equivFin IH)))

lemma smloadI_clean {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH]
    [DecidableEq IH] (inpZ : IZ → P) (inpH : IH → P) (fs : K → Bits (IZ ⊕ IH) → Bool)
    (y : Bits P) :
    Circ.listFn (smloadI inpZ inpH fs) (Sum.elim y fun _ => false) =
      Sum.elim y (Sum.elim (fun k => fs k (Sum.elim (y ∘ inpZ) (y ∘ inpH))) fun _ => false) := by
  unfold smloadI
  rw [smload_clean]
  congr 3
  funext k
  congr 1
  funext v
  rcases v with v | v <;> simp

lemma cost_smloadI {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH]
    [DecidableEq IH] (inpZ : IZ → P) (inpH : IH → P) (fs : K → Bits (IZ ⊕ IH) → Bool) :
    ((smloadI inpZ inpH fs).map Gate.cost).sum =
      2 * ((2 ^ Fintype.card IH - 1) + (2 ^ Fintype.card IZ - 1)) +
        Fintype.card K * 2 ^ Fintype.card IZ :=
  cost_smload _ _

/-! ### Lengths (description sizes) -/

lemma length_sload_le {ι : Type*} {Lz Lh : ℕ} (ez : Bits (Fin Lz) → ι) (eh : Bits (Fin Lh) → ι)
    (s : ι) (f : Bits (Fin (Lz + Lh)) → Bool) (t : ι) :
    (Circ.sload ez eh s f t).length ≤ 2 ^ Lz * (2 * 2 ^ Lh + 1) := by
  unfold Circ.sload
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((allBits Lz).map fun c =>
    (Circ.sloadOne ez eh s f t c).length) (2 * 2 ^ Lh + 1) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      simp only [Circ.sloadOne, List.length_append, List.length_cons, List.length_nil]
      have := Circ.length_parityLoad_le eh (fun a => f (Fin.append c a)) s
      omega)
  simpa [length_allBits] using h

lemma length_sdec (inp : Fin (mz + mh) → P) :
    (sdec (K := K) inp).length ≤ 2 * 2 ^ mh + 2 * 2 ^ mz := by
  simp only [sdec, List.length_append, Circ.length_decoder]
  have h1 : 2 ^ (mh + 1) - 1 ≤ 2 * 2 ^ mh := by rw [pow_succ]; omega
  have h2 : 2 ^ (mz + 1) - 1 ≤ 2 * 2 ^ mz := by rw [pow_succ]; omega
  omega

lemma length_sloadsL_le (fs : K → Bits (Fin (mz + mh)) → Bool) :
    (sloadsL (P := P) fs).length ≤ Fintype.card K * (2 ^ mz * (2 * 2 ^ mh + 1)) := by
  unfold sloadsL
  rw [List.length_flatMap]
  have h := List.sum_le_card_nsmul ((Finset.univ.toList : List K).map fun k =>
    (Circ.sload (indZW P K mz mh) (indHW P K mz mh) (scWS P K mz mh) (fs k)
      (ldWS P mz mh k)).length) (2 ^ mz * (2 * 2 ^ mh + 1)) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨k, -, rfl⟩ := hx
      exact length_sload_le _ _ _ _ _)
  simpa [Finset.length_toList] using h

/-- The length of a split multi-load. -/
lemma length_smload_le (inp : Fin (mz + mh) → P) (fs : K → Bits (Fin (mz + mh)) → Bool) :
    (smload inp fs).length ≤
      4 * (2 ^ mh + 2 ^ mz) + Fintype.card K * (2 ^ mz * (2 * 2 ^ mh + 1)) := by
  unfold smload
  simp only [List.length_append, List.length_reverse]
  have h1 := length_sdec (K := K) (P := P) inp
  have h2 := length_sloadsL_le (P := P) fs
  omega

lemma length_smloadI_le {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH]
    [DecidableEq IH] (inpZ : IZ → P) (inpH : IH → P) (fs : K → Bits (IZ ⊕ IH) → Bool) :
    (smloadI inpZ inpH fs).length ≤
      4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        Fintype.card K * (2 ^ Fintype.card IZ * (2 * 2 ^ Fintype.card IH + 1)) :=
  length_smload_le _ _

end SLoad

section CondTS

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]
  {K : Type} [Fintype K] [DecidableEq K]

/-- **A template controlled by functions of a split input** (split version of `LFree.condT`). -/
@[irreducible] noncomputable def LFree.condTS {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH] [DecidableEq IH]
    (inpZ : IZ → Lw ⊕ X) (inpH : IH → Lw ⊕ X) (fs : K → Bits (IZ ⊕ IH) → Bool)
    (tm : List (Gate X × K)) (hnd : ∀ p ∈ tm, p.1.wires.Nodup)
    (hpres : ∀ x, ∀ p ∈ tm, Pres p.1.op
      (fun r => fun k => fs k (Sum.elim (Sum.elim x r ∘ inpZ) (Sum.elim x r ∘ inpH)))) :
    LFree Lw X (fun x => gsub (fun r => fun k =>
        fs k (Sum.elim (Sum.elim x r ∘ inpZ) (Sum.elim x r ∘ inpH)))
        (fun kv => Node.maskT tm kv))
      (3 * tm.length + (4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        2 * Fintype.card K * 2 ^ Fintype.card IZ))
      (2 + Fintype.card K + 2 ^ Fintype.card IZ + 2 ^ Fintype.card IH)
      (11 * tm.length + 2 * (4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        Fintype.card K * (2 ^ Fintype.card IZ * (2 * 2 ^ Fintype.card IH + 1)))) := by
  have hl := length_smloadI_le inpZ inpH fs
  have h := LFree.computedR (smloadI inpZ inpH fs) (by
      intro g hg; exact smload_classical _ _ g hg)
    (fun x r => fun k => fs k (Sum.elim (Sum.elim x r ∘ inpZ) (Sum.elim x r ∘ inpH)))
    (fun z v => smload_persistent _ _ z v)
    (fun y => by rw [smloadI_clean]; simp only [Sum.elim_comp_inl_inr])
    (LFree.maskT (Lw := Lw) tm hnd)
    (fun x k r r' hne => Pres.maskT' _ tm (hpres x) k r r' hne)
  rw [cost_smloadI] at h
  refine h.weaken ?_ ?_ ?_
  · have hn : 2 * ((2 ^ Fintype.card IH - 1) + (2 ^ Fintype.card IZ - 1)) +
        Fintype.card K * 2 ^ Fintype.card IZ ≤ 2 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        Fintype.card K * 2 ^ Fintype.card IZ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.sub_le _ 1)
        (Nat.sub_le _ 1))) _
    have hn' : ((2 * ((2 ^ Fintype.card IH - 1) + (2 ^ Fintype.card IZ - 1)) +
        Fintype.card K * 2 ^ Fintype.card IZ : ℕ) : ℝ) ≤
        2 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
          Fintype.card K * 2 ^ Fintype.card IZ := by exact_mod_cast hn
    linarith
  · simp only [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_unit]
    push_cast
    linarith
  · have hl' : ((smloadI inpZ inpH fs).length : ℝ) ≤
        4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
          Fintype.card K * (2 ^ Fintype.card IZ * (2 * 2 ^ Fintype.card IH + 1)) := by
      exact_mod_cast hl
    push_cast
    linarith

end CondTS

section WordS

variable {Lw X : Type} [Fintype Lw] [DecidableEq Lw] [Fintype X] [DecidableEq X]

/-- **A word selected by a split label** (split version of `LFree.word`). -/
@[irreducible] noncomputable def LFree.wordS {IZ IH : Type} [Fintype IZ] [DecidableEq IZ] [Fintype IH] [DecidableEq IH]
    (inpZ : IZ → Lw) (inpH : IH → Lw) (K₀ : ℕ)
    (W : Bits (IZ ⊕ IH) → List (Gate X)) (hW : ∀ v, (W v).length ≤ K₀) :
    LFree Lw X (fun x => Circ.listOp (W (Sum.elim (x ∘ inpZ) (x ∘ inpH))))
      (3 * (K₀ * (libW X).length) + (4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        2 * (K₀ * (libW X).length) * 2 ^ Fintype.card IZ))
      (2 + K₀ * (libW X).length + 2 ^ Fintype.card IZ + 2 ^ Fintype.card IH)
      (11 * (K₀ * (libW X).length) + 2 * (4 * (2 ^ Fintype.card IH + 2 ^ Fintype.card IZ) +
        K₀ * (libW X).length * (2 ^ Fintype.card IZ * (2 * 2 ^ Fintype.card IH + 1)))) := by
  choose bs hbs1 hbs2 using fun v => exists_maskW_word X K₀ (W v) (hW v)
  have hnd : ∀ p ∈ tmK (tmplW X K₀), p.1.wires.Nodup := fun p hp =>
    nodup_of_mem_tmplW X (mem_tmK _ p hp)
  have h := LFree.condTS (Lw := Lw) (Sum.inl ∘ inpZ) (Sum.inl ∘ inpH)
    (fun (i : Fin (tmplW X K₀).length) v => (bs v).getD i false) (tmK (tmplW X K₀)) hnd
    (fun x p _ r r' _ => rfl)
  have hl : ((tmK (tmplW X K₀)).length : ℝ) = K₀ * (libW X).length := by
    rw [length_tmK, length_tmplW]; push_cast; ring
  have hk : (Fintype.card (Fin (tmplW X K₀).length) : ℝ) = K₀ * (libW X).length := by
    rw [Fintype.card_fin, length_tmplW]; push_cast; ring
  refine (h.congrM fun x => ?_).weaken (le_of_eq (by rw [hl, hk])) (le_of_eq (by rw [hk]))
    (le_of_eq (by rw [hl, hk]))
  show gsub (fun _ => fun (i : Fin (tmplW X K₀).length) =>
      (bs (Sum.elim (x ∘ inpZ) (x ∘ inpH))).getD i false)
    (fun kv => Node.maskT (tmK (tmplW X K₀)) kv) = _
  rw [gsub_const', maskT_tmK, ofFn_getD_eq _ (hbs1 _), hbs2]

end WordS


end Node

end Graded
