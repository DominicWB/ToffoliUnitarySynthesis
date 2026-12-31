import GradedSynthesis.Semantics.PhaseFeed
import GradedSynthesis.Semantics.Decoder
import GradedSynthesis.Parity.Frame
import GradedSynthesis.LeafCall.Table

/-!
# One XOR lookup by one phase (Section 7.1)

A preserved outer label `x` (`L` bits) selects a table `f x` of `2^ah · 2^al` words of `K` bits,
addressed by a high index `i` (`ah` bits) and a low index `j` (`al` bits). With
`w = max(2^ah, 2^al K)` (Eq. (187)) the lookup XORs `f x i j` into a destination register of `K`
qubits:

* Hadamards on the destination turn its value `z` into the Fourier variable `y`;
* a classical circuit `R` writes the one-hot indicators `[i = a]` into the first `2^ah` wires of
  the port `pa` and the `2^al K` words `[j = l] y` into the first `2^al K` wires of the port `pb`;
* one consumption of the pending phase state of the padded matrix `F_x`
  (`LeafCall.tableMatF`, row `a` the concatenation of the words `f x a l`) applies
  `(-1)^{aᵀ F_x b} = (-1)^{y · f x i j}` (`phase_prepR`);
* `R` is reversed and the Hadamards are applied again (`hReg_conj_mask`).

Every one of the `2^{2w}` corrected records acts as `2^{-w}` times the XOR lookup, for any
destination value, with every local register clean afterwards, including the measured resource
(`Wires.records`; with indicator-loaded corrections `Wires.records_ind`). Zero-bit address parts
(`ah = 0` or `al = 0`) and unequal padded sides are included. Other pending states outside the
lookup's scratch survive it (`Wires.xorOp_comm_pending`).

Resources (`Wires.counts_circ_le`, `Wires.legal_circ`, `Wires.counts_ind`): at most `6w + T`
Toffoli gates and `18w + B` operations before legalisation, where `T` and `B` are the Toffoli and
gate counts of the correction; the supply of the resource is not counted here.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace XorLk

open LeafCall (wd hiIx loIx eIdx rIdx tableMatF)

/-- The registers of one lookup: the label, the high and low address, the destination, the two
phase ports, the low indicators and the resource. -/
abbrev Reg (L ah al K : ℕ) : Type :=
  Fin L ⊕ Fin ah ⊕ Fin al ⊕ Fin K ⊕ Fin (wd ah al K) ⊕ Fin (wd ah al K) ⊕ Bits (Fin al) ⊕
    Fin (wd ah al K + wd ah al K)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L ah al K : ℕ}

/-- The wires of one lookup: an injective placement of its registers. -/
structure Wires (ι : Type*) (L ah al K : ℕ) where
  /-- The placement. -/
  e : Reg L ah al K → ι
  /-- Distinct registers use distinct wires. -/
  inj : Function.Injective e

namespace Wires

variable (W : Wires ι L ah al K)

/-- The label. -/
def lab (i : Fin L) : ι := W.e (.inl i)
/-- The high address. -/
def hi (i : Fin ah) : ι := W.e (.inr (.inl i))
/-- The low address. -/
def lo (i : Fin al) : ι := W.e (.inr (.inr (.inl i)))
/-- The destination. -/
def dst (k : Fin K) : ι := W.e (.inr (.inr (.inr (.inl k))))
/-- The first phase port. -/
def pa (t : Fin (wd ah al K)) : ι := W.e (.inr (.inr (.inr (.inr (.inl t)))))
/-- The second phase port. -/
def pb (t : Fin (wd ah al K)) : ι := W.e (.inr (.inr (.inr (.inr (.inr (.inl t))))))
/-- The low indicators. -/
def ind (β : Bits (Fin al)) : ι := W.e (.inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))))
/-- The resource. -/
def res (k : Fin (wd ah al K + wd ah al K)) : ι :=
  W.e (.inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))))
/-- The phase port `(pa, pb)`. -/
def port : Fin (wd ah al K + wd ah al K) → ι := Fin.append W.pa W.pb

/-- The high indicator for the address `h`, on the first `2^ah` wires of `pa`. -/
noncomputable def paHi (h : Bits (Fin ah)) : ι := W.pa (hiIx ah al K ((eIdx ah).symm h))

/-- The copy of bit `k` under the low address `β`, on the first `2^al K` wires of `pb`. -/
noncomputable def pbLo (p : Bits (Fin al) × Fin K) : ι := W.pb (loIx ah al K ((rIdx al K).symm p))

/-- The registers changed or read by the classical part. -/
def isWork : Reg L ah al K → Prop
  | .inl _ => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr _)))))) => False
  | _ => True

/-- The wires of the classical part and of the destination Hadamards. -/
def Work (v : ι) : Prop := ∃ q, isWork q ∧ W.e q = v

lemma ne_of {a b : Reg L ah al K} (h : a ≠ b) : W.e a ≠ W.e b := fun h' => h (W.inj h')

lemma dst_inj : Function.Injective W.dst := fun a b h => by simpa using W.inj h
lemma pa_inj : Function.Injective W.pa := fun a b h => by simpa using W.inj h
lemma pb_inj : Function.Injective W.pb := fun a b h => by simpa using W.inj h
lemma ind_inj : Function.Injective W.ind := fun a b h => by simpa using W.inj h
lemma res_inj : Function.Injective W.res := fun a b h => by simpa using W.inj h

lemma paHi_inj : Function.Injective W.paHi := fun a b h => by
  have h1 := W.pa_inj h
  have h2 : (eIdx ah).symm a = (eIdx ah).symm b :=
    Fin.ext (by simpa using congrArg Fin.val h1)
  exact (eIdx ah).symm.injective h2

lemma pbLo_inj : Function.Injective W.pbLo := fun a b h => by
  have h1 := W.pb_inj h
  have h2 : (rIdx al K).symm a = (rIdx al K).symm b :=
    Fin.ext (by simpa using congrArg Fin.val h1)
  exact (rIdx al K).symm.injective h2

@[simp] lemma port_castAdd (t : Fin (wd ah al K)) : W.port (Fin.castAdd _ t) = W.pa t :=
  Fin.append_left _ _ _
@[simp] lemma port_natAdd (t : Fin (wd ah al K)) : W.port (Fin.natAdd _ t) = W.pb t :=
  Fin.append_right _ _ _

lemma port_cases (k : Fin (wd ah al K + wd ah al K)) :
    (∃ t, W.port k = W.pa t) ∨ ∃ t, W.port k = W.pb t := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) k
  · exact Or.inl ⟨t, W.port_castAdd t⟩
  · exact Or.inr ⟨t, W.port_natAdd t⟩

lemma lab_ne_res (i : Fin L) (k) : W.lab i ≠ W.res k := W.ne_of (by simp)
lemma res_ne_port (k j : Fin (wd ah al K + wd ah al K)) : W.res k ≠ W.port j := by
  rcases W.port_cases j with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;> exact W.ne_of (by simp)

/-- The wire conditions of the consumption. -/
lemma feedWires : FeedWires W.res W.port W.lab :=
  ⟨W.res_inj, W.res_ne_port, W.lab_ne_res⟩

lemma not_work_lab (i : Fin L) : ¬W.Work (W.lab i) := by
  rintro ⟨q, hq, h⟩
  rw [lab] at h
  rw [W.inj h] at hq
  exact hq
lemma not_work_res (k) : ¬W.Work (W.res k) := by
  rintro ⟨q, hq, h⟩
  rw [res] at h
  rw [W.inj h] at hq
  exact hq
lemma work_hi (i : Fin ah) : W.Work (W.hi i) := ⟨.inr (.inl i), trivial, rfl⟩
lemma work_lo (i : Fin al) : W.Work (W.lo i) := ⟨.inr (.inr (.inl i)), trivial, rfl⟩
lemma work_dst (k : Fin K) : W.Work (W.dst k) := ⟨.inr (.inr (.inr (.inl k))), trivial, rfl⟩
lemma work_pa (t) : W.Work (W.pa t) := ⟨.inr (.inr (.inr (.inr (.inl t)))), trivial, rfl⟩
lemma work_pb (t) : W.Work (W.pb t) := ⟨.inr (.inr (.inr (.inr (.inr (.inl t))))), trivial, rfl⟩
lemma work_ind (β) : W.Work (W.ind β) :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))), trivial, rfl⟩

end Wires

/-! ### The classical part -/

namespace Wires

section Gates

variable (W : Wires ι L ah al K)

/-- The high decoder: one-hot indicators of the high address on `pa`. -/
noncomputable def decHi : List (Gate ι) := Circ.decoder ah W.hi W.paHi

/-- The low decoder: one-hot indicators of the low address. -/
def decLo : List (Gate ι) := Circ.decoder al W.lo W.ind

/-- The copy indices `(β, k)`. -/
def copyIdx (al K : ℕ) : List (Bits (Fin al) × Fin K) :=
  (allBits al).flatMap fun β => (List.finRange K).map fun k => (β, k)

/-- The copy `pb_{β,k} ⊕= [j = β] y_k`. -/
noncomputable def copyBlk (p : Bits (Fin al) × Fin K) : List (Gate ι) :=
  [Gate.toffoli (W.ind p.1) (W.dst p.2) (W.pbLo p)]

/-- The `2^al K` controlled copies. -/
noncomputable def copies : List (Gate ι) := (copyIdx al K).flatMap W.copyBlk

/-- **The classical part `R`**: the two decoders and the copies. -/
noncomputable def prepR : List (Gate ι) := W.decHi ++ W.decLo ++ W.copies

/-- The gates before the consumption: Hadamards on the destination, then `R`. -/
noncomputable def pre : List (Gate ι) := Circ.hReg W.dst ++ W.prepR

/-- The gates after the consumption: `R` reversed, then Hadamards on the destination. -/
noncomputable def post : List (Gate ι) := W.prepR.reverse ++ Circ.hReg W.dst

lemma nodup_copyIdx (al K : ℕ) : (copyIdx al K).Nodup := by
  unfold copyIdx
  rw [List.nodup_flatMap]
  refine ⟨fun β _ => (List.nodup_finRange K).map fun a b h => by simpa using h, ?_⟩
  refine (nodup_allBits al).pairwise_of_forall_ne fun β _ β' _ hne => ?_
  rw [Function.onFun, List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨k, -, rfl⟩ := hp
  obtain ⟨k', -, h⟩ := hp'
  exact hne (congrArg Prod.fst h).symm

lemma mem_copyIdx (p : Bits (Fin al) × Fin K) : p ∈ copyIdx al K := by
  unfold copyIdx
  rw [List.mem_flatMap]
  exact ⟨p.1, mem_allBits al _, List.mem_map.2 ⟨p.2, List.mem_finRange _, rfl⟩⟩

lemma copies_classical : ∀ g ∈ W.copies, Circ.Classical g := by
  intro g hg
  simp only [copies, copyBlk, List.mem_flatMap, List.mem_singleton] at hg
  obtain ⟨p, -, rfl⟩ := hg
  trivial

lemma prepR_classical : ∀ g ∈ W.prepR, Circ.Classical g := by
  intro g hg
  simp only [prepR, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact W.copies_classical g hg

/-- The classical part acts on the work wires. -/
lemma frame_prepR : Circ.Frame W.prepR W.Work := by
  intro g hg v hv
  simp only [prepR, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · rcases Circ.decoder_frame _ _ _ g hg v hv with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact W.work_hi i
    · exact W.work_pa _
  · rcases Circ.decoder_frame _ _ _ g hg v hv with ⟨i, rfl⟩ | ⟨a, rfl⟩
    · exact W.work_lo i
    · exact W.work_ind a
  · simp only [copies, copyBlk, List.mem_flatMap, List.mem_singleton] at hg
    obtain ⟨p, -, rfl⟩ := hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact W.work_ind _
    · exact W.work_dst _
    · exact W.work_pb _

lemma frame_hReg_dst : Circ.Frame (Circ.hReg W.dst) W.Work := by
  intro g hg v hv
  obtain ⟨k, rfl⟩ := Parity.frame_hReg W.dst g hg v hv
  exact W.work_dst k

lemma frame_pre : Circ.Frame W.pre W.Work := by
  intro g hg
  simp only [pre, List.mem_append] at hg
  rcases hg with hg | hg
  · exact W.frame_hReg_dst g hg
  · exact W.frame_prepR g hg

lemma frame_post : Circ.Frame W.post W.Work := by
  intro g hg
  simp only [post, List.mem_append, List.mem_reverse] at hg
  rcases hg with hg | hg
  · exact W.frame_prepR g hg
  · exact W.frame_hReg_dst g hg

end Gates

/-! ### The action of `R` on clean ports -/

section Spec

variable (W : Wires ι L ah al K)

/-- Clean phase ports and low indicators. -/
def Clean (z : Bits ι) : Prop :=
  (∀ t, z (W.pa t) = false) ∧ (∀ t, z (W.pb t) = false) ∧ ∀ β, z (W.ind β) = false

lemma paHi_eq (i : Fin (2 ^ ah)) : W.paHi (eIdx ah i) = W.pa (hiIx ah al K i) := by
  simp [Wires.paHi]

lemma pbLo_eq (j : Fin (2 ^ al * K)) : W.pbLo (rIdx al K j) = W.pb (loIx ah al K j) := by
  simp [Wires.pbLo]

/-- **The classical part on clean ports**: the high indicators, the low indicators and the
copies, all other wires unchanged. -/
theorem listFn_prepR (z : Bits ι) (hz : W.Clean z) :
    (∀ h, Circ.listFn W.prepR z (W.paHi h) = decide (z ∘ W.hi = h)) ∧
    (∀ t : Fin (wd ah al K), ¬ t.val < 2 ^ ah → Circ.listFn W.prepR z (W.pa t) = false) ∧
    (∀ p, Circ.listFn W.prepR z (W.pbLo p) = (decide (z ∘ W.lo = p.1) && z (W.dst p.2))) ∧
    (∀ t : Fin (wd ah al K), ¬ t.val < 2 ^ al * K → Circ.listFn W.prepR z (W.pb t) = false) ∧
    (∀ v, (∀ t, W.pa t ≠ v) → (∀ t, W.pb t ≠ v) → (∀ β, W.ind β ≠ v) →
      Circ.listFn W.prepR z v = z v) := by
  obtain ⟨hpa, hpb, hind⟩ := hz
  -- the high decoder
  obtain ⟨h1a, h1b⟩ := Circ.listFn_decoder ah W.hi W.paHi W.paHi_inj
    (fun i a => W.ne_of (by simp)) z (fun a => hpa _)
  set z₁ := Circ.listFn (Circ.decoder ah W.hi W.paHi) z with hz₁
  have off1 : ∀ v, (∀ a, W.paHi a ≠ v) → z₁ v = z v := h1b
  have z₁_ind : ∀ β, z₁ (W.ind β) = false := fun β => by
    rw [off1 (W.ind β) (fun a => W.ne_of (by simp)), hind]
  have z₁_lo : z₁ ∘ W.lo = z ∘ W.lo :=
    funext fun i => off1 (W.lo i) (fun a => W.ne_of (by simp))
  -- the low decoder
  obtain ⟨h2a, h2b⟩ := Circ.listFn_decoder al W.lo W.ind W.ind_inj
    (fun i a => W.ne_of (by simp)) z₁ z₁_ind
  set z₂ := Circ.listFn (Circ.decoder al W.lo W.ind) z₁ with hz₂
  have off2 : ∀ v, (∀ β, W.ind β ≠ v) → z₂ v = z₁ v := h2b
  -- the copies
  have hcp := Circ.listFn_flatMap_disjoint (copyIdx al K) (nodup_copyIdx al K) W.copyBlk
    (fun p v => v = W.pbLo p) (fun v => (∃ β, W.ind β = v) ∨ ∃ k, W.dst k = v)
    (fun p _ g hg v hv => by
      simp only [copyBlk, List.mem_singleton] at hg
      subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inl rfl)
    (fun p _ g hg v hv => by
      simp only [copyBlk, List.mem_singleton] at hg
      subst hg
      simp only [Gate.targets, List.mem_singleton] at hv
      exact hv)
    (fun p _ q _ hpq v hp hq => hpq (W.pbLo_inj (hp.symm.trans hq)))
    (fun p _ v hp hS => by
      subst hp
      rcases hS with ⟨β, hβ⟩ | ⟨k, hk⟩
      · exact W.ne_of (a := .inr (.inr (.inr (.inr (.inr (.inr (.inl β)))))))
          (b := .inr (.inr (.inr (.inr (.inr (.inl _)))))) (by simp) hβ
      · exact W.ne_of (a := .inr (.inr (.inr (.inl k))))
          (b := .inr (.inr (.inr (.inr (.inr (.inl _)))))) (by simp) hk)
    z₂
  have hR : Circ.listFn W.prepR z = Circ.listFn ((copyIdx al K).flatMap W.copyBlk) z₂ := by
    simp only [prepR, decHi, decLo, copies, Circ.listFn_append, Function.comp_apply, hz₁, hz₂]
  rw [hR]
  have off3 : ∀ v, (∀ p, W.pbLo p ≠ v) →
      Circ.listFn ((copyIdx al K).flatMap W.copyBlk) z₂ v = z₂ v :=
    fun v hv => hcp.2 v fun p _ h => hv p h.symm
  refine ⟨fun h => ?_, fun t ht => ?_, fun p => ?_, fun t ht => ?_, fun v hpa' hpb' hind' => ?_⟩
  · rw [off3 (W.paHi h) (fun p => W.ne_of (by simp)),
      off2 (W.paHi h) (fun β => W.ne_of (by simp)), h1a]
  · have hne : ∀ a, W.paHi a ≠ W.pa t := by
      intro a h
      have := congrArg Fin.val (W.pa_inj h)
      simp only [LeafCall.hiIx_val] at this
      exact ht (this ▸ Fin.isLt _)
    rw [off3 (W.pa t) (fun p => W.ne_of (by simp)), off2 (W.pa t) (fun β => W.ne_of (by simp)),
      off1 (W.pa t) hne, hpa]
  · rw [hcp.1 p (mem_copyIdx p) (W.pbLo p) rfl]
    have h1 : W.ind p.1 ≠ W.pbLo p := W.ne_of (by simp)
    have h2 : W.dst p.2 ≠ W.pbLo p := W.ne_of (by simp)
    simp only [copyBlk, Circ.listFn_cons, Circ.listFn_nil, Function.comp_apply, id, Gate.fn,
      tofFun, h1, h2, false_or, if_false, Function.update_self]
    rw [off2 (W.pbLo p) (fun β => W.ne_of (by simp)),
      off1 (W.pbLo p) (fun a => W.ne_of (by simp)), h2a,
      off2 (W.dst p.2) (fun β => W.ne_of (by simp)),
      off1 (W.dst p.2) (fun a => W.ne_of (by simp)), z₁_lo]
    have h0 : z (W.pbLo p) = false := hpb _
    rw [h0]
    simp
  · have hne : ∀ p, W.pbLo p ≠ W.pb t := by
      intro p h
      have := congrArg Fin.val (W.pb_inj h)
      simp only [LeafCall.loIx_val] at this
      exact ht (this ▸ Fin.isLt _)
    rw [off3 (W.pb t) hne, off2 (W.pb t) (fun β => W.ne_of (by simp)),
      off1 (W.pb t) (fun a => W.ne_of (by simp)), hpb]
  · rw [off3 v (fun p h => hpb' _ h), off2 v hind', off1 v (fun a h => hpa' _ h)]

end Spec

/-! ### The phase -/

section Phase

variable (W : Wires ι L ah al K)

/-- The table of label `x` as a function of the address parts, in `ZMod 2`. -/
def tabZ (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (x : Bits (Fin L)) :
    Bits (Fin ah) → Bits (Fin al) → Fin K → ZMod 2 := fun h β k => bv (f x h β k)

/-- **The padded matrix `F_x`** of (187): row `a` is the concatenation of the words `f x a l`,
zero-padded to the width `w = max(2^ah, 2^al K)` on both sides. -/
noncomputable def lkF (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (x : Bits (Fin L)) : Matrix (Fin (wd ah al K)) (Fin (wd ah al K)) (ZMod 2) :=
  tableMatF (tabZ f x)

/-- The matrix of the phase state on the port `(pa, pb)`. -/
noncomputable def lkQ (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (x : Bits (Fin L)) :
    Matrix (Fin (wd ah al K + wd ah al K)) (Fin (wd ah al K + wd ah al K)) (ZMod 2) :=
  Parity.blockQ (lkF f x)

/-- **The phase of the lookup.** After `R` on clean ports, the phase of `F_x` between the ports
is `(-1)^{y · f x i j}` for the destination value `y`. -/
theorem phase_prepR (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits ι) (hz : W.Clean z) :
    zquad (lkQ f (z ∘ W.lab)) (Circ.listFn W.prepR z ∘ W.port) =
      zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)) := by
  obtain ⟨hA, -, hC, hD, hE⟩ := W.listFn_prepR z hz
  set z₃ := Circ.listFn W.prepR z with hz₃
  have hlab : z₃ ∘ W.lab = z ∘ W.lab := funext fun i =>
    hE _ (fun t => W.ne_of (by simp)) (fun t => W.ne_of (by simp)) (fun β => W.ne_of (by simp))
  set x := z ∘ W.lab with hx
  set i₀ := z ∘ W.hi with hi₀
  set j₀ := z ∘ W.lo with hj₀
  rw [lkQ, Parity.zquad_blockQ,
    show (z₃ ∘ W.port) ∘ Fin.castAdd (wd ah al K) = z₃ ∘ W.pa from funext fun t => by
      simp only [Function.comp_apply, Wires.port, Fin.append_left],
    show (z₃ ∘ W.port) ∘ Fin.natAdd (wd ah al K) = z₃ ∘ W.pb from funext fun t => by
      simp only [Function.comp_apply, Wires.port, Fin.append_right],
    LeafCall.zbil_eq_zdot_mvBits]
  -- only the copy columns contribute
  have hinj : Function.Injective (loIx ah al K) := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  have hcols : zdot (z₃ ∘ W.pb) (mvBits (lkF f x)ᵀ (z₃ ∘ W.pa)) =
      ∑ j : Fin (2 ^ al * K), bv (z₃ (W.pb (loIx ah al K j))) *
        bv (mvBits (lkF f x)ᵀ (z₃ ∘ W.pa) (loIx ah al K j)) := by
    unfold zdot
    calc ∑ c, bv ((z₃ ∘ W.pb) c) * bv (mvBits (lkF f x)ᵀ (z₃ ∘ W.pa) c)
        = ∑ c ∈ Finset.univ.map ⟨loIx ah al K, hinj⟩,
            bv ((z₃ ∘ W.pb) c) * bv (mvBits (lkF f x)ᵀ (z₃ ∘ W.pa) c) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c _ hc
          have : ¬ c.val < 2 ^ al * K := fun h =>
            hc (Finset.mem_map.2 ⟨⟨c, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hD c this, bv]
      _ = _ := by rw [Finset.sum_map]; rfl
  rw [hcols]
  -- each copy column
  have hcol : ∀ j : Fin (2 ^ al * K),
      bv (z₃ (W.pb (loIx ah al K j))) * bv (mvBits (lkF f x)ᵀ (z₃ ∘ W.pa) (loIx ah al K j)) =
        bv (decide (j₀ = (rIdx al K j).1) && z (W.dst (rIdx al K j).2)) *
          bv (f x i₀ (rIdx al K j).1 (rIdx al K j).2) := by
    intro j
    rw [← W.pbLo_eq j, hC, lkF, LeafCall.mvBits_tableMatF_loIx]
    have hpa : ∀ ie : Fin (2 ^ ah), (z₃ ∘ W.pa) (hiIx ah al K ie) = decide (i₀ = eIdx ah ie) := by
      intro ie
      simp only [Function.comp_apply]
      rw [← W.paHi_eq ie, hA]
    simp_rw [hpa]
    rw [show (∑ ie, tabZ f x (eIdx ah ie) (rIdx al K j).1 (rIdx al K j).2 *
        bv (decide (i₀ = eIdx ah ie))) = tabZ f x i₀ (rIdx al K j).1 (rIdx al K j).2 from
      LeafCall.sum_tf_onehot (tabZ f x) i₀ _ _]
    rw [tabZ, LeafCall.decide_bv_eq_one]
  simp_rw [hcol]
  rw [(rIdx al K).sum_comp (fun p => bv (decide (j₀ = p.1) && z (W.dst p.2)) * bv (f x i₀ p.1 p.2)),
    Fintype.sum_prod_type, Finset.sum_eq_single j₀]
  · unfold zdot
    apply Finset.sum_congr rfl
    intro k _
    simp
  · intro β _ hβ
    apply Finset.sum_eq_zero
    intro k _
    rw [decide_eq_false (Ne.symm hβ)]
    simp [bv]
  · simp

end Phase

end Wires

/-! ### Hadamard conjugation of a linear phase -/

/-- **Hadamard conjugation of a linear phase.** For a mask `m` that does not read the injective
register `xb`, Hadamards on `xb` turn the phase `(-1)^{z_b · m(z)}` into the classical map
`z_b ↦ z_b ⊕ m(z)`. -/
theorem hReg_conj_mask {w : ℕ} {xb : Fin w → ι} (hb : Function.Injective xb)
    (m : Bits ι → Bits (Fin w)) (hm : ∀ z v, m (regSet xb v z) = m z) :
    Circ.listOp (Circ.hReg xb) * mono id (fun z => sgn (zdot (z ∘ xb) (m z))) *
        Circ.listOp (Circ.hReg xb) =
      mono (fun z => regSet xb (bxor (z ∘ xb) (m z)) z) (fun _ => 1) := by
  ext z'' z
  set mz := m z with hmz
  have e1 : (Circ.listOp (Circ.hReg xb) * mono id (fun z => sgn (zdot (z ∘ xb) (m z))) *
      Circ.listOp (Circ.hReg xb)) z'' z =
      ∑ v : Bits (Fin w), Circ.listOp (Circ.hReg xb) z'' (regSet xb v z) *
        sgn (zdot v mz) * (invSqrt2 ^ w * sgn (zdot v (z ∘ xb))) := by
    rw [Matrix.mul_apply]
    simp_rw [LeafCall.listOp_hReg_col hb _ z, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [mul_mono_apply]
    simp only [id]
    rw [hm, regSet_comp hb]
  rw [e1]
  simp_rw [Circ.listOp_hReg hb z'']
  have hoff : ∀ v, (∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = regSet xb v z v') ↔
      (∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = z v') := by
    intro v
    constructor
    · intro h v' hv'
      rw [h v' hv', regSet_apply_of_not_mem _ _ _ hv']
    · intro h v' hv'
      rw [h v' hv', regSet_apply_of_not_mem _ _ _ hv']
  simp_rw [hoff, regSet_comp hb]
  rw [mono_apply]
  by_cases h0 : ∀ v' : ι, (¬∃ i, xb i = v') → z'' v' = z v'
  · simp only [if_pos h0]
    have hsum : ∑ v : Bits (Fin w), invSqrt2 ^ w * sgn (zdot (z'' ∘ xb) v) * sgn (zdot v mz) *
        (invSqrt2 ^ w * sgn (zdot v (z ∘ xb))) =
        invSqrt2 ^ w * invSqrt2 ^ w *
          ∑ v : Bits (Fin w), sgn (zdot (bxor (bxor (z'' ∘ xb) mz) (z ∘ xb)) v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [zdot_bxor_left, zdot_bxor_left, sgn_add, sgn_add, zdot_comm mz v, zdot_comm (z ∘ xb) v]
      ring
    rw [hsum, sum_sgn_zdot]
    have hiff : bxor (bxor (z'' ∘ xb) mz) (z ∘ xb) = bzero ↔ z'' ∘ xb = bxor (z ∘ xb) mz := by
      constructor
      · intro h
        have h' := congrArg (fun u => bxor u (bxor (z ∘ xb) mz)) h
        simp only [bxor_zero_left] at h'
        rw [← h']
        funext i
        simp only [bxor]
        cases (z'' ∘ xb) i <;> cases mz i <;> cases (z ∘ xb) i <;> rfl
      · intro h
        rw [h]
        funext i
        simp only [bxor, bzero]
        cases mz i <;> cases (z ∘ xb) i <;> rfl
    have htarget : z'' = regSet xb (bxor (z ∘ xb) mz) z ↔ z'' ∘ xb = bxor (z ∘ xb) mz :=
      (regSet_eq_iff hb _ _ _).trans ⟨fun h => h.1, fun h => ⟨h, h0⟩⟩
    by_cases ht : z'' ∘ xb = bxor (z ∘ xb) mz
    · rw [if_pos (hiff.2 ht), if_pos (htarget.2 ht)]
      exact LeafCall.invSqrt2_pow_sq_mul_two_pow w
    · rw [if_neg (fun h => ht (hiff.1 h)), if_neg (fun h => ht (htarget.1 h))]
      ring
  · simp only [if_neg h0, zero_mul, Finset.sum_const_zero]
    rw [if_neg]
    intro h
    apply h0
    intro v' hv'
    rw [h, regSet_apply_of_not_mem _ _ _ hv']

/-! ### One corrected record -/

namespace Wires

variable (W : Wires ι L ah al K)

/-- **The XOR lookup** `|x, i, j, z⟩ ↦ |x, i, j, z ⊕ f x i j⟩`, identity on all other wires. -/
noncomputable def xorOp (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) : Op ι :=
  mono (fun z => regSet W.dst (bxor (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo))) z)
    (fun _ => 1)

lemma indep_clean : Parity.Indep (fun v => ∃ k, W.dst k = v) W.Clean := by
  intro z z' hz
  have hne : ∀ q : Reg L ah al K, (∀ k, q ≠ .inr (.inr (.inr (.inl k)))) →
      z (W.e q) = z' (W.e q) := fun q hq =>
    hz _ (by rintro ⟨k, hk⟩; exact hq k (W.inj hk).symm)
  have hpa : ∀ t, z (W.pa t) = z' (W.pa t) := fun t => hne _ (by simp)
  have hpb : ∀ t, z (W.pb t) = z' (W.pb t) := fun t => hne _ (by simp)
  have hind : ∀ β, z (W.ind β) = z' (W.ind β) := fun β => hne _ (by simp)
  simp only [Clean, hpa, hpb, hind]

/-- **The per-record identity.** On clean ports and indicators the gates around the consumption,
with the applied phase `D_{F_x}` between them, act as the XOR lookup. -/
theorem post_selQ_pre (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {Kc : Type*} (E : Matrix (Bits ι) Kc ℂ) (hE : ∀ z k, E z k ≠ 0 → W.Clean z) :
    Circ.listOp W.post * (selQ W.lab W.port (lkQ f) * (Circ.listOp W.pre * E)) =
      W.xorOp f * E := by
  set H := Circ.listOp (Circ.hReg W.dst)
  have hpost : Circ.listOp W.post = H * Circ.listOp W.prepR.reverse := by
    rw [post, Circ.listOp_append]
  have hpre : Circ.listOp W.pre = Circ.listOp W.prepR * H := by
    rw [pre, Circ.listOp_append]
  have hconj := Parity.listOp_conj_mono_id W.prepR_classical
    (fun y => sgn (zquad (lkQ f (y ∘ W.lab)) (y ∘ W.port)))
  have hsuppH : ∀ z k, (H * E) z k ≠ 0 → W.Clean z :=
    Parity.supp_listOp_mul (Parity.frame_hReg W.dst) W.indep_clean hE
  have hph : mono id (fun z => sgn (zquad (lkQ f ((Circ.listFn W.prepR z) ∘ W.lab))
        (Circ.listFn W.prepR z ∘ W.port))) * (H * E) =
      mono id (fun z => sgn (zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)))) * (H * E) := by
    apply Circ.mono_id_mul_congr
    intro z k hzk
    have hc := hsuppH z k hzk
    have hlab : Circ.listFn W.prepR z ∘ W.lab = z ∘ W.lab := funext fun i =>
      (W.listFn_prepR z hc).2.2.2.2 _ (fun t => W.ne_of (by simp)) (fun t => W.ne_of (by simp))
        (fun β => W.ne_of (by simp))
    rw [hlab, W.phase_prepR f z hc]
  have hmask := hReg_conj_mask W.dst_inj (fun z => f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo))
    (fun z v => by
      have h1 : regSet W.dst v z ∘ W.lab = z ∘ W.lab :=
        regSet_comp_of_disjoint (fun i j => W.ne_of (by simp)) v z
      have h2 : regSet W.dst v z ∘ W.hi = z ∘ W.hi :=
        regSet_comp_of_disjoint (fun i j => W.ne_of (by simp)) v z
      have h3 : regSet W.dst v z ∘ W.lo = z ∘ W.lo :=
        regSet_comp_of_disjoint (fun i j => W.ne_of (by simp)) v z
      rw [h1, h2, h3])
  calc Circ.listOp W.post * (selQ W.lab W.port (lkQ f) * (Circ.listOp W.pre * E))
      = H * ((Circ.listOp W.prepR.reverse * selQ W.lab W.port (lkQ f) *
          Circ.listOp W.prepR) * (H * E)) := by
        rw [hpost, hpre]; simp only [Matrix.mul_assoc]
    _ = H * (mono id (fun z => sgn (zquad (lkQ f ((Circ.listFn W.prepR z) ∘ W.lab))
          (Circ.listFn W.prepR z ∘ W.port))) * (H * E)) := by
        rw [selQ, hconj]
    _ = (H * mono id (fun z => sgn (zdot (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)))) *
          H) * E := by
        rw [hph]; simp only [Matrix.mul_assoc]
    _ = W.xorOp f * E := by rw [hmask]; rfl

end Wires

/-! ### The measured circuit and its records -/

namespace Wires

variable (W : Wires ι L ah al K)

/-- **The lookup circuit**: the gates `pre`, the consumption of the phase state on `res` through
the port with the corrections `corr`, and the gates `post`. -/
noncomputable def circ (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι)) : Circ ι :=
  (Circ.ofList W.pre).seq ((Circ.feedWith W.res W.port corr).seq (Circ.ofList W.post))

lemma indep_selQ (Q : Bits (Fin L) →
    Matrix (Fin (wd ah al K + wd ah al K)) (Fin (wd ah al K + wd ah al K)) (ZMod 2)) :
    Parity.Indep W.Work (fun z => sgn (zquad (Q (z ∘ W.lab)) (z ∘ W.res))) := by
  intro z z' hz
  have h1 : z ∘ W.lab = z' ∘ W.lab := funext fun i => hz _ (W.not_work_lab i)
  have h2 : z ∘ W.res = z' ∘ W.res := funext fun k => hz _ (W.not_work_res k)
  simp only [h1, h2]

/-- The gates before the consumption commute with the pending phase state. -/
lemma comm_pre_pending (Q : Bits (Fin L) →
    Matrix (Fin (wd ah al K + wd ah al K)) (Fin (wd ah al K + wd ah al K)) (ZMod 2)) :
    Circ.listOp W.pre * (selQ W.lab W.res Q * Circ.listOp (Circ.hReg W.res)) =
      selQ W.lab W.res Q * Circ.listOp (Circ.hReg W.res) * Circ.listOp W.pre := by
  have h1 : selQ W.lab W.res Q * Circ.listOp W.pre = Circ.listOp W.pre * selQ W.lab W.res Q :=
    Parity.mono_id_comm_listOp W.frame_pre (W.indep_selQ Q)
  have h2 : Circ.listOp W.pre * Circ.listOp (Circ.hReg W.res) =
      Circ.listOp (Circ.hReg W.res) * Circ.listOp W.pre :=
    Parity.listOp_comm_of_disjoint W.frame_pre (Parity.frame_hReg W.res)
      (fun v hv ⟨k, hk⟩ => W.not_work_res k (hk ▸ hv))
  rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

/-- **One XOR lookup by one phase, for any valid correction.** Let the input carry the pending
phase state of `F_x` on the clean resource (possibly with other pending states and an arbitrary
reference, all off the lookup's registers), clean ports and low indicators, and inputs on which
the corrections are valid. Every one of the `2^{2w}` records of the circuit acts as
`2^{-w} Σ_{x,i,j,z} |x, i, j, z ⊕ f x i j⟩⟨x, i, j, z|`, the identity on all other wires; the
ports, the indicators and the measured resource are clean afterwards. -/
theorem records (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr W.lab W.port (lkQ f) G) (hG : Parity.Indep W.Work G)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ W.res = bzero ∧ W.Clean z ∧ G z) :
    RecordsAre (W.circ corr) (selQ W.lab W.res (lkQ f) * Circ.listOp (Circ.hReg W.res) * E)
      (W.xorOp f * E) 1 (teleWeights (wd ah al K)) := by
  unfold circ
  apply RecordsAre.ofList_seq
  rw [← Matrix.mul_assoc, W.comm_pre_pending, Matrix.mul_assoc]
  have hE1 : ∀ z k, (Circ.listOp W.pre * E) z k ≠ 0 → z ∘ W.res = bzero ∧ G z := by
    refine Parity.supp_listOp_mul W.frame_pre ?_ (fun z k h => ⟨(hE z k h).1, (hE z k h).2.2⟩)
    intro z z' hz
    have h2 : z ∘ W.res = z' ∘ W.res := funext fun k => hz _ (W.not_work_res k)
    show (z ∘ W.res = bzero ∧ G z) = (z' ∘ W.res = bzero ∧ G z')
    rw [h2, hG z z' hz]
  have h := Parity.RecordsAre.seq_ofList (gs := W.post)
    (RecordsAre.feedWith W.feedWires (lkQ f) hc hE1)
  rwa [W.post_selQ_pre f E (fun z k h => (hE z k h).2.1)] at h

lemma indep_goodInd {e : Bits (Fin L) → ι} {t : ι} (hew : ∀ a, ¬W.Work (e a))
    (htw : ¬W.Work t) : Parity.Indep W.Work (GoodInd W.lab e t) := by
  intro z z' hz
  have h1 : z ∘ W.lab = z' ∘ W.lab := funext fun i => hz _ (W.not_work_lab i)
  have h2 : ∀ a, z (e a) = z' (e a) := fun a => hz _ (hew a)
  have h3 : z t = z' t := hz _ htw
  simp only [GoodInd, h1, h2, h3]

/-- **One XOR lookup with indicator-loaded corrections**, from one-hot indicators `e` of the label
and a clean load wire `t`, both off the lookup's work wires. -/
theorem records_ind (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {e : Bits (Fin L) → ι} {t : ι} (hpt : ∀ k, W.port k ≠ t) (het : ∀ a, e a ≠ t)
    (hew : ∀ a, ¬W.Work (e a)) (htw : ¬W.Work t)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ W.res = bzero ∧ W.Clean z ∧ GoodInd W.lab e t z) :
    RecordsAre (W.circ (Circ.feedCorr e t W.port (lkQ f)))
      (selQ W.lab W.res (lkQ f) * Circ.listOp (Circ.hReg W.res) * E)
      (W.xorOp f * E) 1 (teleWeights (wd ah al K)) :=
  W.records f (feedCorr_valid hpt het) (W.indep_goodInd hew htw) hE

end Wires

/-! ### Resources of one lookup -/

/-- Legalisation keeps every record relation. -/
lemma RecordsAre.legal_iff {c : Circ ι} {Kc Kc' : Type*} [Fintype Kc'] {E : Matrix (Bits ι) Kc ℂ}
    {E' : Matrix (Bits ι) Kc' ℂ} {V : Matrix Kc' Kc ℂ} {γ : List ℝ} :
    RecordsAre (Circ.legal c) E E' V γ ↔ RecordsAre c E E' V γ := by
  unfold RecordsAre
  rw [Circ.recs_legal]

lemma length_decoder : ∀ (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι),
    (Circ.decoder k x e).length = 2 ^ (k + 1) - 1
  | 0, _, _ => rfl
  | k + 1, x, e => by
    simp only [Circ.decoder, List.length_append, length_decoder k, List.length_flatMap,
      List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_allBits]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    simp only [smul_eq_mul]
    rw [pow_succ 2 (k + 1)]
    omega

lemma tof_decoder (k : ℕ) (x : Fin k → ι) (e : Bits (Fin k) → ι) :
    ((Circ.decoder k x e).map Gate.tof).sum = 2 ^ k - 1 := by
  rw [← Circ.cost_decoder k x e]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact (Gate.cost_eq_tof (Circ.decoder_classical k x e g hg).noT).symm

lemma length_hReg {m : ℕ} (r : Fin m → ι) : (Circ.hReg r).length = m := by
  simp [Circ.hReg, Circ.hLayer]

lemma tof_hReg {m : ℕ} (r : Fin m → ι) : ((Circ.hReg r).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  simp only [Circ.hReg, Circ.hLayer, List.map_map, List.mem_map] at hn
  obtain ⟨v, _, rfl⟩ := hn
  rfl

lemma length_copyIdx (al K : ℕ) : (Wires.copyIdx al K).length = 2 ^ al * K := by
  simp only [Wires.copyIdx, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, length_allBits, smul_eq_mul]

namespace Wires

variable (W : Wires ι L ah al K)

lemma length_copies : W.copies.length = 2 ^ al * K := by
  simp only [copies, copyBlk, List.length_flatMap, List.length_singleton, List.map_const',
    List.sum_replicate, length_copyIdx, smul_eq_mul, mul_one]

lemma tof_copies : (W.copies.map Gate.tof).sum = 2 ^ al * K := by
  have : W.copies.map Gate.tof = List.replicate W.copies.length 1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun n hn => ?_⟩
    simp only [List.mem_map, copies, copyBlk, List.mem_flatMap, List.mem_singleton] at hn
    obtain ⟨g, ⟨p, -, rfl⟩, rfl⟩ := hn
    rfl
  rw [this, List.sum_replicate, smul_eq_mul, mul_one, W.length_copies]

/-- `R` has `2^{ah+1} - 1 + 2^{al+1} - 1 + 2^al K` gates. -/
lemma length_prepR :
    W.prepR.length = (2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K := by
  simp only [prepR, decHi, decLo, List.length_append, length_decoder, W.length_copies]

/-- `R` has `2^ah - 1 + 2^al - 1 + 2^al K` Toffoli gates. -/
lemma tof_prepR : (W.prepR.map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
  simp only [prepR, decHi, decLo, List.map_append, List.sum_append, tof_decoder, W.tof_copies]

lemma noT_pre : ∀ g ∈ W.pre, g.NoT := by
  intro g hg
  simp only [pre, List.mem_append] at hg
  rcases hg with hg | hg
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨v, _, rfl⟩ := hg
    trivial
  · exact (W.prepR_classical g hg).noT

lemma noT_post : ∀ g ∈ W.post, g.NoT := by
  intro g hg
  simp only [post, List.mem_append, List.mem_reverse] at hg
  rcases hg with hg | hg
  · exact (W.prepR_classical g hg).noT
  · simp only [Circ.hReg, Circ.hLayer, List.mem_map] at hg
    obtain ⟨v, _, rfl⟩ := hg
    trivial

/-- **Toffoli count of one lookup**: the two decoders and the copies twice, plus the
correction. -/
theorem tofCount_circ (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι)) (T : ℕ)
    (h : ∀ s, ((corr s).map Gate.tof).sum ≤ T) :
    (W.circ corr).tofCount ≤ 2 * ((2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K) + T := by
  have hf := tofCount_feedWith_le W.res W.port corr T h
  simp only [circ, Circ.tofCount_seq, Circ.tofCount_ofList]
  have h1 : (W.pre.map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
    simp only [pre, List.map_append, List.sum_append, tof_hReg, W.tof_prepR, zero_add]
  have h2 : (W.post.map Gate.tof).sum = (2 ^ ah - 1) + (2 ^ al - 1) + 2 ^ al * K := by
    simp only [post, List.map_append, List.sum_append, tof_hReg, List.map_reverse,
      List.sum_reverse, W.tof_prepR, add_zero]
  omega

/-- **Operations of one lookup**: Hadamards, decoders and copies twice, `2w` CNOTs, the
measurement and reset of `2w` qubits, and the correction. -/
theorem opCount_circ (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι)) (B : ℕ)
    (h : ∀ s, (corr s).length ≤ B) :
    (W.circ corr).opCount ≤ 2 * (K + ((2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K)) +
      ((wd ah al K + wd ah al K) + (2 * (wd ah al K + wd ah al K) + B)) := by
  have hf := opCount_feedWith_le W.res W.port corr B h
  simp only [circ, Circ.opCount_seq, Circ.opCount_ofList]
  have h1 : W.pre.length = K + ((2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K) := by
    simp only [pre, List.length_append, length_hReg, W.length_prepR]
  have h2 : W.post.length = K + ((2 ^ (ah + 1) - 1) + (2 ^ (al + 1) - 1) + 2 ^ al * K) := by
    simp only [post, List.length_append, List.length_reverse, length_hReg, W.length_prepR]
    omega
  omega

/-- **The bounds of Section 7.1** for `K ≥ 1`: at most `6w` Toffoli gates and `18w` operations
besides the correction. -/
theorem counts_circ_le (hK : 1 ≤ K) (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι))
    (T B : ℕ) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T) (hB : ∀ s, (corr s).length ≤ B) :
    (W.circ corr).tofCount ≤ 6 * wd ah al K + T ∧
      (W.circ corr).opCount ≤ 18 * wd ah al K + B := by
  have hh : 2 ^ ah ≤ wd ah al K := le_max_left _ _
  have hl : 2 ^ al * K ≤ wd ah al K := le_max_right _ _
  have hμ : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  have hk : K ≤ 2 ^ al * K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos al)
  have e1 : 2 ^ (ah + 1) = 2 * 2 ^ ah := by rw [pow_succ]; ring
  have e2 : 2 ^ (al + 1) = 2 * 2 ^ al := by rw [pow_succ]; ring
  have t := W.tofCount_circ corr T hT
  have o := W.opCount_circ corr B hB
  rw [e1, e2] at o
  constructor <;> omega

/-- The lookup has no `T` or `T†` gates when its corrections have none. -/
lemma noT_circ (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι))
    (h : ∀ s, ∀ g ∈ corr s, g.NoT) : (W.circ corr).NoT :=
  Circ.NoT.seq (Circ.noT_ofList W.noT_pre)
    (Circ.NoT.seq (noT_feedWith W.res W.port corr h) (Circ.noT_ofList W.noT_post))

/-- **The elementary lookup**: after legalisation the circuit is elementary and has the same
records, at most the same Toffoli count and at most three times the operations. -/
theorem legal_circ (corr : Bits (Fin (wd ah al K + wd ah al K)) → List (Gate ι))
    (h : ∀ s, ∀ g ∈ corr s, g.NoT) :
    (Circ.legal (W.circ corr)).Elem ∧ (Circ.legal (W.circ corr)).recs = (W.circ corr).recs ∧
      (Circ.legal (W.circ corr)).tofCount ≤ (W.circ corr).tofCount ∧
      (Circ.legal (W.circ corr)).opCount ≤ 3 * (W.circ corr).opCount :=
  ⟨Circ.elem_legal (W.noT_circ corr h), Circ.recs_legal _, Circ.tofCount_legal_le _,
    Circ.opCount_legal_le _⟩

/-- **The indicator-loaded lookup**: elementary after legalisation, with the records of
`records_ind`, at most `6w` Toffoli gates and at most `3(18w + (2w+1)(2·2^L+1))` operations. -/
theorem counts_ind (hK : 1 ≤ K) (e : Bits (Fin L) → ι) (t : ι)
    (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    (Circ.legal (W.circ (Circ.feedCorr e t W.port (lkQ f)))).Elem ∧
      (Circ.legal (W.circ (Circ.feedCorr e t W.port (lkQ f)))).tofCount ≤ 6 * wd ah al K ∧
      (Circ.legal (W.circ (Circ.feedCorr e t W.port (lkQ f)))).opCount ≤
        3 * (18 * wd ah al K + (wd ah al K + wd ah al K + 1) * (2 * 2 ^ L + 1)) := by
  have hnoT : ∀ s, ∀ g ∈ Circ.feedCorr e t W.port (lkQ f) s, g.NoT := by
    intro s g hg
    simp only [Circ.feedCorr, Circ.loadBlock, Circ.parityLoad, List.mem_append, List.mem_flatMap,
      List.mem_map, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (⟨k, _, ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩)⟩ | ((⟨x, _, rfl⟩ | rfl) | ⟨x, _, rfl⟩))
      <;> trivial
  obtain ⟨hE, -, hT, hO⟩ := W.legal_circ _ hnoT
  have hc := W.counts_circ_le hK (Circ.feedCorr e t W.port (lkQ f)) 0
    ((wd ah al K + wd ah al K + 1) * (2 * 2 ^ L + 1))
    (fun s => by
      rw [Nat.le_zero]
      apply List.sum_eq_zero
      intro n hn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
      exact feedCorr_noT s g hg)
    (fun s => length_feedCorr_le W.port (lkQ f) s)
  refine ⟨hE, ?_, ?_⟩
  · have := hc.1; omega
  · have := hc.2; omega

/-- **Wires of one lookup**: the label, the address, the destination, `w + w` port wires,
`2^al ≤ w` low indicators and `2w` resource wires. -/
lemma card_reg : Fintype.card (Reg L ah al K) =
    L + (ah + (al + (K + (wd ah al K + (wd ah al K + (2 ^ al + (wd ah al K + wd ah al K))))))) := by
  simp [Reg, Fintype.card_sum]

lemma scratch_le (hK : 1 ≤ K) :
    wd ah al K + wd ah al K + 2 ^ al + (wd ah al K + wd ah al K) ≤ 5 * wd ah al K := by
  have hl : 2 ^ al * K ≤ wd ah al K := le_max_right _ _
  have hμ : 2 ^ al ≤ 2 ^ al * K := Nat.le_mul_of_pos_right _ hK
  omega

end Wires

/-! ### Spectators -/

lemma mul_comm_of_three {n : Type*} [Fintype n] [DecidableEq n] {A B C S : Matrix n n ℂ}
    (hA : A * S = S * A) (hB : B * S = S * B) (hC : C * S = S * C) :
    A * B * C * S = S * (A * B * C) := by
  calc A * B * C * S = A * B * (C * S) := by rw [Matrix.mul_assoc]
    _ = A * B * (S * C) := by rw [hC]
    _ = A * (B * S) * C := by simp only [Matrix.mul_assoc]
    _ = A * (S * B) * C := by rw [hB]
    _ = (A * S) * B * C := by simp only [Matrix.mul_assoc]
    _ = (S * A) * B * C := by rw [hA]
    _ = S * (A * B * C) := by simp only [Matrix.mul_assoc]

namespace Wires

variable (W : Wires ι L ah al K)

/-- The XOR lookup changes only the destination. -/
lemma supp_xorOp_mul (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {P : Bits ι → Prop} (hP : Parity.Indep (fun v => ∃ k, W.dst k = v) P) {Kc : Type*}
    {Y : Matrix (Bits ι) Kc ℂ} (hY : ∀ z k, Y z k ≠ 0 → P z) :
    ∀ z k, (W.xorOp f * Y) z k ≠ 0 → P z := by
  intro z k hz
  rw [xorOp, Matrix.mul_apply] at hz
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [mono_apply] at hy
  split_ifs at hy with h
  · rw [h, hP _ y (fun v hv => regSet_apply_of_not_mem _ _ _ hv)]
    exact hY y k (right_ne_zero_of_mul hy)
  · exact absurd (zero_mul _) hy

/-- **Unused pending states survive the lookup.** A pending phase state on a resource register
`r'` off the lookup's work wires and label, with a matrix selected by labels `lab'` off the work
wires, commutes with the XOR lookup on clean inputs. -/
theorem xorOp_comm_pending (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {n L' : ℕ} {lab' : Fin L' → ι} {r' : Fin n → ι}
    (Q' : Bits (Fin L') → Matrix (Fin n) (Fin n) (ZMod 2))
    (hl' : ∀ i, ¬W.Work (lab' i)) (hrw : ∀ k, ¬W.Work (r' k)) (hrl : ∀ k i, r' k ≠ W.lab i)
    {Kc : Type*} (Y : Matrix (Bits ι) Kc ℂ) (hY : ∀ z k, Y z k ≠ 0 → W.Clean z) :
    W.xorOp f * (selQ lab' r' Q' * Circ.listOp (Circ.hReg r') * Y) =
      selQ lab' r' Q' * Circ.listOp (Circ.hReg r') * (W.xorOp f * Y) := by
  set S := selQ lab' r' Q'
  set H := Circ.listOp (Circ.hReg r')
  set A := Circ.listOp W.post
  set B := selQ W.lab W.port (lkQ f)
  set C := Circ.listOp W.pre
  -- the pending state keeps the inputs clean
  have hcl : Parity.Indep (fun v => ∃ k, r' k = v) W.Clean := by
    intro z z' hz
    have hpa : ∀ t, z (W.pa t) = z' (W.pa t) := fun t =>
      hz _ (by rintro ⟨k, hk⟩; exact hrw k (hk ▸ W.work_pa t))
    have hpb : ∀ t, z (W.pb t) = z' (W.pb t) := fun t =>
      hz _ (by rintro ⟨k, hk⟩; exact hrw k (hk ▸ W.work_pb t))
    have hind : ∀ β, z (W.ind β) = z' (W.ind β) := fun β =>
      hz _ (by rintro ⟨k, hk⟩; exact hrw k (hk ▸ W.work_ind β))
    simp only [Clean, hpa, hpb, hind]
  have hY' : ∀ z k, (S * H * Y) z k ≠ 0 → W.Clean z := by
    intro z k hz
    rw [Matrix.mul_assoc] at hz
    exact Parity.supp_mono_id_mul (Parity.supp_listOp_mul (Parity.frame_hReg r') hcl hY) z k hz
  rw [← W.post_selQ_pre f _ hY', ← W.post_selQ_pre f Y hY]
  -- the commutations
  have iS : Parity.Indep W.Work (fun z => sgn (zquad (Q' (z ∘ lab')) (z ∘ r'))) := by
    intro z z' hz
    have h1 : z ∘ lab' = z' ∘ lab' := funext fun i => hz _ (hl' i)
    have h2 : z ∘ r' = z' ∘ r' := funext fun k => hz _ (hrw k)
    simp only [h1, h2]
  have hdis : ∀ v, W.Work v → ¬∃ k, r' k = v := fun v hv ⟨k, hk⟩ => hrw k (hk ▸ hv)
  have hCS : C * S = S * C := (Parity.mono_id_comm_listOp W.frame_pre iS).symm
  have hAS : A * S = S * A := (Parity.mono_id_comm_listOp W.frame_post iS).symm
  have hBS : B * S = S * B := mono_id_mul_comm _ _
  have hCH : C * H = H * C :=
    Parity.listOp_comm_of_disjoint W.frame_pre (Parity.frame_hReg r') hdis
  have hAH : A * H = H * A :=
    Parity.listOp_comm_of_disjoint W.frame_post (Parity.frame_hReg r') hdis
  have hBH : B * H = H * B := by
    apply Parity.mono_id_comm_listOp (Parity.frame_hReg r')
    intro z z' hz
    have h1 : z ∘ W.lab = z' ∘ W.lab :=
      funext fun i => hz _ (by rintro ⟨k, hk⟩; exact hrl k i hk)
    have h2 : z ∘ W.port = z' ∘ W.port := by
      funext k
      rcases W.port_cases k with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp only [Function.comp_apply, ht]
      · exact hz _ (by rintro ⟨j, hj⟩; exact hrw j (hj ▸ W.work_pa t))
      · exact hz _ (by rintro ⟨j, hj⟩; exact hrw j (hj ▸ W.work_pb t))
    simp only [h1, h2]
  have hT : A * B * C * (S * H) = S * H * (A * B * C) := by
    rw [← Matrix.mul_assoc, mul_comm_of_three hAS hBS hCS, Matrix.mul_assoc S,
      mul_comm_of_three hAH hBH hCH, ← Matrix.mul_assoc]
  calc A * (B * (C * (S * H * Y))) = A * B * C * (S * H) * Y := by
        simp only [Matrix.mul_assoc]
    _ = S * H * (A * B * C) * Y := by rw [hT]
    _ = S * H * (A * (B * (C * Y))) := by simp only [Matrix.mul_assoc]

end Wires

/-! ### The XOR as a permutation -/

namespace Wires

variable (W : Wires ι L ah al K)

/-- The basis map of the XOR lookup. -/
noncomputable def xorMap (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits ι) : Bits ι :=
  regSet W.dst (bxor (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo))) z

lemma xorOp_eq (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) :
    W.xorOp f = mono (W.xorMap f) (fun _ => 1) := rfl

lemma xorMap_apply_of_not_dst (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits ι) (v : ι) (hv : ∀ k, W.dst k ≠ v) : W.xorMap f z v = z v :=
  regSet_apply_of_not_mem _ _ _ fun ⟨k, hk⟩ => hv k hk

lemma xorMap_lab (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (z : Bits ι) :
    W.xorMap f z ∘ W.lab = z ∘ W.lab :=
  funext fun i => W.xorMap_apply_of_not_dst f z _ fun k => W.ne_of (by simp)
lemma xorMap_hi (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (z : Bits ι) :
    W.xorMap f z ∘ W.hi = z ∘ W.hi :=
  funext fun i => W.xorMap_apply_of_not_dst f z _ fun k => W.ne_of (by simp)
lemma xorMap_lo (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (z : Bits ι) :
    W.xorMap f z ∘ W.lo = z ∘ W.lo :=
  funext fun i => W.xorMap_apply_of_not_dst f z _ fun k => W.ne_of (by simp)

lemma xorMap_dst (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K)) (z : Bits ι) :
    W.xorMap f z ∘ W.dst = bxor (z ∘ W.dst) (f (z ∘ W.lab) (z ∘ W.hi) (z ∘ W.lo)) :=
  regSet_comp W.dst_inj _ _

lemma xorMap_xorMap (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (z : Bits ι) : W.xorMap f (W.xorMap f z) = z := by
  have h := W.xorMap_dst f z
  rw [xorMap, W.xorMap_lab, W.xorMap_hi, W.xorMap_lo, h, xorMap, regSet_regSet]
  conv_rhs => rw [← regSet_self W.dst_inj z]
  congr 1
  funext k
  simp [bxor]

/-- Columns of a product with the XOR on the left. -/
lemma xorOp_mul_apply (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    {Kc : Type*} (A : Matrix (Bits ι) Kc ℂ) (z : Bits ι) (k : Kc) :
    (W.xorOp f * A) z k = A (W.xorMap f z) k := by
  rw [xorOp_eq, Matrix.mul_apply, Finset.sum_eq_single (W.xorMap f z)]
  · rw [mono_apply, if_pos (W.xorMap_xorMap f z).symm, one_mul]
  · intro u _ hu
    rw [mono_apply, if_neg, zero_mul]
    rintro rfl
    exact hu (W.xorMap_xorMap f u).symm
  · simp

/-- Entries of a product with the XOR on the right. -/
lemma mul_xorOp_apply (f : Bits (Fin L) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (A : Op ι) (y z : Bits ι) : (A * W.xorOp f) y z = A y (W.xorMap f z) := by
  rw [xorOp_eq, mul_mono_apply, mul_one]

end Wires

end XorLk

end Graded
