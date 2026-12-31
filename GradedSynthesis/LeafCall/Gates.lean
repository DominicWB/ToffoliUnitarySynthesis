import GradedSynthesis.LeafCall.Wires
import GradedSynthesis.Programs.Lookup
import GradedSynthesis.Phys.CallCore

/-!
# Fed large-leaf calls III: classical gate lists and the classical states

No label is decoded: the address is read directly from the address wires `adW` (split by `eAd`),
the enable and grade from their wires, and the table only through the bilinear module.

* `gA` (classical): one-hot indicators of the two address parts (`gEH`, `gEL`) and the flags
  `fw = k ∧ g`, `bw = k ∧ ¬g` (one Toffoli and two CNOTs, `gFl`). `listFn_gA`: on the clean
  input `zc` it produces the state `s₁` (`τ₁` on the temporaries).
* `Lmap` (the linear map `R ^= Fᵀ e_high`, `φL`) maps `s₁` to `s₂` (`τ₂`: the table rows of the
  high address loaded into the registers) and back.
* `gCp` (Toffolis `prog ^= [low = β] ∧ R_β`; the lookup lemma of the construction with a cubic
  amplification step uses a low-address swap tree) maps `s₂` to `s₃` (`τ₃`: the selected
  program in the program register).

All states are `labSt τ`: the persistent wires carry an arbitrary value, the temporaries are
determined by the selector value (caller label and cell label).
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace LeafCall

namespace LCallB

variable (G : LCallB)

/-! ### Selector values and selected data -/

/-- The address of a selector value. -/
def adrS (ℓ : Bits G.Sel) : Bits (AdG G.h G.j) := ℓ ∘ G.adS
/-- The enable bit of a selector value. -/
def enV (ℓ : Bits G.Sel) : Bool := ℓ G.enS
/-- The grade of a selector value. -/
def grV (ℓ : Bits G.Sel) : Bool := ℓ G.grS

/-- The program codes of all addresses at a caller-label value. -/
def cs (y : Bits G.LC) : Bits (AdG G.h G.j) → Bits (Fin G.K) := fun ad => G.tabB y (altOf ad)

/-- The selected program. -/
def pcode (ℓ : Bits G.Sel) : Bits (Fin G.K) := G.cs (ℓ ∘ Sum.inl) (G.adrS ℓ)

/-- The table function of a caller-label value. -/
def tfI (y : Bits G.LC) : Bits (Fin G.ah) → Bits (Fin G.al) → Fin G.K → ZMod 2 :=
  fun h β j => bv (G.cs y (adrMk G.eAd h β) j)

/-- The table matrix at a caller-label value. -/
noncomputable def Fx (y : Bits G.LC) : Matrix (Fin G.w) (Fin G.w) (ZMod 2) :=
  tableMatI G.eAd (G.cs y)

lemma Fx_eq (y : Bits G.LC) : G.Fx y = tableMatF (G.tfI y) := rfl

/-! ### The states -/

/-- Clean temporaries. -/
def τ₀ (_ : Bits G.Sel) : Bits G.Tmp := fun _ => false

/-- The temporaries after `gA`. -/
def τ₁ (ℓ : Bits G.Sel) : Bits G.Tmp
  | .eh h => decide (adrHi G.eAd (G.adrS ℓ) = h)
  | .el b => decide (adrLo G.eAd (G.adrS ℓ) = b)
  | .fw => G.enV ℓ && G.grV ℓ
  | .bw => G.enV ℓ && !G.grV ℓ
  | _ => false

/-- The temporaries after the load event: the table rows of the high address. -/
def τ₂ (ℓ : Bits G.Sel) : Bits G.Tmp
  | .reg b j => G.cs (ℓ ∘ Sum.inl) (adrMk G.eAd (adrHi G.eAd (G.adrS ℓ)) b) j
  | t => G.τ₁ ℓ t

/-- The temporaries after the copy: the selected program. -/
def τ₃ (ℓ : Bits G.Sel) : Bits G.Tmp
  | .prog j => G.pcode ℓ j
  | t => G.τ₂ ℓ t

/-- The clean input. -/
def zc : Bits G.Pers → Bits G.Wire := labSt (Q := G.Q) G.τ₀
def s₁ : Bits G.Pers → Bits G.Wire := labSt (Q := G.Q) G.τ₁
def s₂ : Bits G.Pers → Bits G.Wire := labSt (Q := G.Q) G.τ₂
def s₃ : Bits G.Pers → Bits G.Wire := labSt (Q := G.Q) G.τ₃

lemma cleanEmb_eq : cleanEmb G.Pers G.Tmp = bemb G.zc := rfl

/-! ### Wire classes -/

/-- Persistent wire classes. -/
def LCB.isP : LCB → Bool
  | .lab => true
  | .en => true
  | .gr => true
  | .adr => true
  | .rin => true
  | .work => true
  | .data => true
  | _ => false

lemma isP_wcls_inl (q : G.Pers) : LCB.isP (G.wcls (Sum.inl q)) = true := by
  rcases q with ((x | k | u | f | i | i) | (a | d)) <;> rfl

lemma wcls_inl_ne (q : G.Pers) {c : LCB} (hc : LCB.isP c = false) :
    G.wcls (Sum.inl q) ≠ c := by
  intro h
  have := G.isP_wcls_inl q
  rw [h, hc] at this
  exact Bool.false_ne_true this

/-! ### The classical prefix `gA` -/

/-- One-hot indicators of the high address part. -/
def gEH : List (Gate G.Wire) := Circ.decoder G.ah G.hiW G.ehW
/-- One-hot indicators of the low address part. -/
def gEL : List (Gate G.Wire) := Circ.decoder G.al G.loW G.elW
/-- The flags: `fw ^= k ∧ g`, `bw ^= k`, `bw ^= fw` (so `bw = k ∧ ¬g` on clean input). -/
def gFl : List (Gate G.Wire) :=
  [Gate.toffoli G.enW G.grW G.fwW, Gate.cnot G.enW G.bwW, Gate.cnot G.fwW G.bwW]

/-- **The classical prefix.** -/
def gA : List (Gate G.Wire) := G.gEH ++ G.gEL ++ G.gFl

lemma gFl_classical : ∀ g ∈ G.gFl, Circ.Classical g := by
  intro g hg
  simp only [gFl, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma gA_classical : ∀ g ∈ G.gA, Circ.Classical g := by
  intro g hg
  simp only [gA, gEH, gEL, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact Circ.decoder_classical _ _ _ g hg
  · exact G.gFl_classical g hg

/-- Wire classes written by `gA`. -/
def LCB.isGA : LCB → Bool
  | .eh => true
  | .el => true
  | .fw => true
  | .bw => true
  | _ => false

lemma targets_gFl : ∀ g ∈ G.gFl, ∀ v ∈ g.targets, v = G.fwW ∨ v = G.bwW := by
  intro g hg v hv
  simp only [gFl, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [Gate.targets, List.mem_singleton] at hv <;>
    simp [hv]

lemma targets_gA : ∀ g ∈ G.gA, ∀ v ∈ g.targets, LCB.isGA (G.wcls v) = true := by
  intro g hg v hv
  simp only [gA, gEH, gEL, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv; rfl
  · obtain ⟨a, rfl⟩ := Circ.decoder_targets _ _ _ g hg v hv; rfl
  · rcases G.targets_gFl g hg v hv with rfl | rfl <;> rfl

/-- Wires not written by `gA` keep their values. -/
lemma listFn_gA_other (z : Bits G.Wire) (v : G.Wire) (hv : LCB.isGA (G.wcls v) = false) :
    Circ.listFn G.gA z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hvt
  rw [G.targets_gA g hg v hvt] at hv
  exact absurd hv (by decide)

/-- Wire classes touched by `gA`. -/
def LCB.isGAw : LCB → Bool
  | .adr => true
  | .en => true
  | .gr => true
  | c => LCB.isGA c

lemma frame_gFl : Circ.Frame G.gFl (fun v => LCB.isGAw (G.wcls v) = true) := by
  intro g hg v hv
  simp only [gFl, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> rfl
  · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  · simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl

lemma frame_gA : Circ.Frame G.gA (fun v => LCB.isGAw (G.wcls v) = true) := by
  have h1 : ∀ {k : ℕ} (x : Fin k → G.Wire) (e : Bits (Fin k) → G.Wire),
      (∀ i, LCB.isGAw (G.wcls (x i)) = true) → (∀ a, LCB.isGAw (G.wcls (e a)) = true) →
      Circ.Frame (Circ.decoder k x e) (fun v => LCB.isGAw (G.wcls v) = true) := by
    intro k x e hx he
    refine (Circ.decoder_frame k x e).mono ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact hx i
    · exact he a
  exact Circ.Frame.append (Circ.Frame.append
    (h1 _ _ (fun i => by rw [G.wcls_hiW]; rfl) (fun _ => rfl))
    (h1 _ _ (fun i => by rw [G.wcls_loW]; rfl) (fun _ => rfl))) G.frame_gFl

/-! ### The flags -/

lemma listFn_gFl (z : Bits G.Wire) :
    Circ.listFn G.gFl z G.fwW = (z G.fwW ^^ (z G.enW && z G.grW)) ∧
      Circ.listFn G.gFl z G.bwW =
        ((z G.bwW ^^ z G.enW) ^^ (z G.fwW ^^ (z G.enW && z G.grW))) := by
  have h1 : G.enW ≠ G.fwW := G.ne_of_wcls (by simp)
  have h2 : G.grW ≠ G.fwW := G.ne_of_wcls (by simp)
  have h3 : G.enW ≠ G.bwW := G.ne_of_wcls (by simp)
  have h4 : G.fwW ≠ G.bwW := G.ne_of_wcls (by simp)
  have e : Circ.listFn G.gFl z =
      cnotFun G.fwW G.bwW (cnotFun G.enW G.bwW (tofFun G.enW G.grW G.fwW z)) := rfl
  rw [e]
  have hz1 : tofFun G.enW G.grW G.fwW z =
      Function.update z G.fwW (z G.fwW ^^ (z G.enW && z G.grW)) := by
    rw [tofFun, if_neg (by rintro (h | h); exacts [h1 h, h2 h])]
  set z1 := tofFun G.enW G.grW G.fwW z with hz1d
  have e1 : z1 G.fwW = (z G.fwW ^^ (z G.enW && z G.grW)) := by
    rw [hz1, Function.update_self]
  have e2 : z1 G.bwW = z G.bwW := by rw [hz1, Function.update_of_ne h4.symm]
  have e3 : z1 G.enW = z G.enW := by rw [hz1, Function.update_of_ne h1]
  have hz2 : cnotFun G.enW G.bwW z1 = Function.update z1 G.bwW (z1 G.bwW ^^ z1 G.enW) := by
    rw [cnotFun, if_neg h3]
  set z2 := cnotFun G.enW G.bwW z1 with hz2d
  have f1 : z2 G.fwW = z1 G.fwW := by rw [hz2, Function.update_of_ne h4]
  have f2 : z2 G.bwW = (z1 G.bwW ^^ z1 G.enW) := by rw [hz2, Function.update_self]
  rw [cnotFun, if_neg h4]
  constructor
  · rw [Function.update_of_ne h4, f1, e1]
  · rw [Function.update_self, f2, f1, e1, e2, e3]

lemma listFn_gFl_other (z : Bits G.Wire) (v : G.Wire) (h1 : v ≠ G.fwW) (h2 : v ≠ G.bwW) :
    Circ.listFn G.gFl z v = z v := by
  apply Circ.listFn_apply_of_not_target
  intro g hg hv
  rcases G.targets_gFl g hg v hv with h | h
  · exact h1 h
  · exact h2 h

/-! ### The state after `gA` -/

/-- **The classical prefix on the clean input.** -/
theorem listFn_gA (p : Bits G.Pers) : Circ.listFn G.gA (G.zc p) = G.s₁ p := by
  set ℓ : Bits G.Sel := p ∘ Sum.inl with hℓ
  -- stage 1: indicators of the high address
  obtain ⟨d1a, d1b⟩ := Circ.listFn_decoder G.ah G.hiW G.ehW G.ehW_injective
    (fun i h => G.ne_of_wcls (by simp)) (G.zc p) (fun h => rfl)
  set z1 := Circ.listFn (Circ.decoder G.ah G.hiW G.ehW) (G.zc p) with hz1
  have u1 : ∀ v, G.wcls v ≠ .eh → z1 v = G.zc p v := fun v hv =>
    d1b v (fun h h' => hv (by rw [← h']; rfl))
  -- stage 2: indicators of the low address
  obtain ⟨d2a, d2b⟩ := Circ.listFn_decoder G.al G.loW G.elW G.elW_injective
    (fun i b => G.ne_of_wcls (by simp)) z1 (fun b => by rw [u1 _ (by simp)]; rfl)
  set z2 := Circ.listFn (Circ.decoder G.al G.loW G.elW) z1 with hz2
  have u2 : ∀ v, G.wcls v ≠ .el → z2 v = z1 v := fun v hv =>
    d2b v (fun b h => hv (by rw [← h]; rfl))
  -- stage 3: the flags
  set z3 := Circ.listFn G.gFl z2 with hz3
  have u3 : ∀ v, G.wcls v ≠ .fw → G.wcls v ≠ .bw → z3 v = z2 v := fun v h1 h2 =>
    G.listFn_gFl_other z2 v (fun h => h1 (by rw [h]; rfl)) (fun h => h2 (by rw [h]; rfl))
  have hfin : Circ.listFn G.gA (G.zc p) = z3 := by
    show Circ.listFn (G.gEH ++ G.gEL ++ G.gFl) (G.zc p) = z3
    rw [Circ.listFn_append, Circ.listFn_append]
    rfl
  have e1 : z2 G.fwW = false := by rw [u2 _ (by simp), u1 _ (by simp)]; rfl
  have e2 : z2 G.bwW = false := by rw [u2 _ (by simp), u1 _ (by simp)]; rfl
  have e3 : z2 G.enW = G.enV ℓ := by rw [u2 _ (by simp), u1 _ (by simp)]; rfl
  have e4 : z2 G.grW = G.grV ℓ := by rw [u2 _ (by simp), u1 _ (by simp)]; rfl
  rw [hfin]
  funext v
  rcases v with q | t
  · rw [u3 _ (G.wcls_inl_ne q rfl) (G.wcls_inl_ne q rfl), u2 _ (G.wcls_inl_ne q rfl),
      u1 _ (G.wcls_inl_ne q rfl)]
    rfl
  · cases t with
    | eh h =>
      show z3 (G.ehW h) = _
      rw [u3 _ (by simp) (by simp), u2 _ (by simp), d1a]
      rfl
    | el b =>
      show z3 (G.elW b) = _
      rw [u3 _ (by simp) (by simp), d2a]
      have hlo : z1 ∘ G.loW = adrLo G.eAd (G.adrS ℓ) := by
        funext i
        rw [Function.comp_apply, u1 _ (by simp)]
        rfl
      rw [hlo]
      rfl
    | fw =>
      show z3 G.fwW = _
      rw [hz3, (G.listFn_gFl z2).1, e1, e3, e4]
      show _ = (G.enV ℓ && G.grV ℓ)
      cases G.enV ℓ <;> cases G.grV ℓ <;> rfl
    | bw =>
      show z3 G.bwW = _
      rw [hz3, (G.listFn_gFl z2).2, e1, e2, e3, e4]
      show _ = (G.enV ℓ && !G.grV ℓ)
      cases G.enV ℓ <;> cases G.grV ℓ <;> rfl
    | _ =>
      rw [u3 _ (by simp [wcls, LTB.cls]) (by simp [wcls, LTB.cls]),
        u2 _ (by simp [wcls, LTB.cls]), u1 _ (by simp [wcls, LTB.cls])]
      rfl

lemma listOp_gA_zc :
    (Circ.listOp G.gA * bemb G.zc : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₁ := by
  rw [listOp_classical_mul_bemb G.gA_classical]
  congr 1
  funext p
  exact G.listFn_gA p

lemma listOp_gA_rev_s₁ :
    (Circ.listOp G.gA.reverse * bemb G.s₁ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) =
      bemb G.zc := by
  rw [listOp_classical_mul_bemb (Circ.classical_reverse G.gA_classical)]
  congr 1
  funext p
  rw [← G.listFn_gA p, Circ.listFn_reverse_apply]

/-! ### The load event as a classical map -/

lemma mono_mul_bemb {α β : Type*} [Fintype α] [DecidableEq α] (φ : α → α) (s : β → α) :
    (mono φ (fun _ => 1) * bemb s : Matrix α β ℂ) = bemb (φ ∘ s) := by
  rw [bemb, mono_mul_mono, bemb]
  congr 1
  funext b
  simp

/-- The caller-label value read from the wires. -/
def labV (z : Bits G.Wire) : Bits G.LC := z ∘ G.labW

/-- The linear map `R ^= Fᵀ e_high` on the module register. -/
noncomputable def φL (z : Bits G.Wire) : Bits G.Wire :=
  regSet G.bpart (bxor (z ∘ G.bpart) (mvBits (G.Fx (G.labV z))ᵀ (z ∘ G.apart))) z

/-- The load event (a monomial operator). -/
noncomputable def Lmap : Op G.Wire := mono G.φL fun _ => 1

lemma labW_ne_bpart (x : G.LC) (j : Fin G.w) : G.bpart j ≠ G.labW x := by
  apply G.ne_of_wcls
  rcases G.wcls_bpart j with h | h <;> rw [h] <;> simp

lemma apart_ne_bpart' (i j : Fin G.w) : G.bpart j ≠ G.apart i := (G.apart_ne_bpart i j).symm

lemma labV_regSet_bpart (v : Bits (Fin G.w)) (z : Bits G.Wire) :
    G.labV (regSet G.bpart v z) = G.labV z := by
  funext x
  exact regSet_apply_of_not_mem v z (G.labW x) (by rintro ⟨i, hi⟩; exact G.labW_ne_bpart x i hi)

lemma φL_labV (z : Bits G.Wire) : G.labV (G.φL z) = G.labV z := G.labV_regSet_bpart _ _

lemma φL_apart (z : Bits G.Wire) : G.φL z ∘ G.apart = z ∘ G.apart :=
  regSet_comp_of_disjoint (fun j i => G.apart_ne_bpart' i j) _ _

lemma φL_involutive : Function.Involutive G.φL := by
  intro z
  have h1 : G.φL z ∘ G.bpart =
      bxor (z ∘ G.bpart) (mvBits (G.Fx (G.labV z))ᵀ (z ∘ G.apart)) :=
    regSet_comp G.bpart_injective _ _
  conv_lhs => rw [φL]
  rw [h1, G.φL_labV, G.φL_apart, bxor_assoc, bxor_self, bxor_zero_right, φL, regSet_regSet,
    regSet_self G.bpart_injective]

lemma s₁_bpart (p : Bits G.Pers) : G.s₁ p ∘ G.bpart = bzero := by
  funext i
  by_cases hi : i.val < 2 ^ G.al * G.K
  · obtain ⟨jr, rfl⟩ : ∃ jr, i = loIx G.ah G.al G.K jr := ⟨⟨i, hi⟩, Fin.ext rfl⟩
    rw [Function.comp_apply, G.bpart_loIx]; rfl
  · obtain ⟨ib, hib⟩ := G.bpart_of_le i (Nat.le_of_not_lt hi)
    rw [Function.comp_apply, hib]; rfl

/-- **The load event on `s₁`.** -/
theorem φL_s₁ (p : Bits G.Pers) : G.φL (G.s₁ p) = G.s₂ p := by
  set ℓ : Bits G.Sel := p ∘ Sum.inl with hℓ
  have hF : G.Fx (G.labV (G.s₁ p)) = tableMatF (G.tfI (ℓ ∘ Sum.inl)) := rfl
  unfold φL
  rw [G.s₁_bpart, bxor_zero_left, hF]
  funext v
  by_cases hv : ∃ i, G.bpart i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [regSet_apply_image G.bpart_injective]
    by_cases hi : i.val < 2 ^ G.al * G.K
    · obtain ⟨jr, rfl⟩ : ∃ jr, i = loIx G.ah G.al G.K jr := ⟨⟨i, hi⟩, Fin.ext rfl⟩
      rw [mvBits_tableMatF_loIx, G.bpart_loIx]
      have hsum : ∑ ie, G.tfI (ℓ ∘ Sum.inl) (eIdx G.ah ie) (rIdx G.al G.K jr).1
          (rIdx G.al G.K jr).2 * bv ((G.s₁ p ∘ G.apart) (hiIx G.ah G.al G.K ie)) =
          G.tfI (ℓ ∘ Sum.inl) (adrHi G.eAd (G.adrS ℓ)) (rIdx G.al G.K jr).1
            (rIdx G.al G.K jr).2 := by
        rw [← sum_tf_onehot (G.tfI (ℓ ∘ Sum.inl)) (adrHi G.eAd (G.adrS ℓ))]
        apply Finset.sum_congr rfl
        intro ie _
        rw [Function.comp_apply, G.apart_hiIx]
        rfl
      rw [hsum, tfI, decide_bv_eq_one]
      rfl
    · obtain ⟨ib, hib⟩ := G.bpart_of_le i (Nat.le_of_not_lt hi)
      rw [mvBits_tableMatF_of_le _ _ _ (Nat.le_of_not_lt hi), hib]
      rfl
  · rw [regSet_apply_of_not_mem _ _ _ hv]
    rcases v with q | t
    · rfl
    · cases t with
      | reg b j =>
        exfalso
        apply hv
        refine ⟨loIx G.ah G.al G.K ((rIdx G.al G.K).symm (b, j)), ?_⟩
        rw [G.bpart_loIx, Equiv.apply_symm_apply]
        rfl
      | _ => rfl

lemma φL_s₂ (p : Bits G.Pers) : G.φL (G.s₂ p) = G.s₁ p := by
  rw [← G.φL_s₁ p, G.φL_involutive]

lemma Lmap_s₁ : (G.Lmap * bemb G.s₁ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₂ := by
  rw [Lmap, mono_mul_bemb]
  congr 1
  funext p
  exact G.φL_s₁ p

lemma Lmap_s₂ : (G.Lmap * bemb G.s₂ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₁ := by
  rw [Lmap, mono_mul_bemb]
  congr 1
  funext p
  exact G.φL_s₂ p

/-! ### The copy into the program register -/

/-- Toffoli triples `prog j ^= el β ∧ reg β j`. -/
noncomputable def cps : List (G.Wire × G.Wire × G.Wire) :=
  (Circ.regPairs G.al G.K).map fun bk => (G.elW bk.1, G.regW bk.1 bk.2, G.progW bk.2)

/-- The copy (and, reversed, the uncopy). -/
noncomputable def gCp : List (Gate G.Wire) := G.cps.map Circ.tofOf

lemma gCp_classical : ∀ g ∈ G.gCp, Circ.Classical g := Circ.xorLayer_classical _

lemma cps_ctrl : ∀ g ∈ G.cps, ∀ g' ∈ G.cps, g.1 ≠ g'.2.2 ∧ g.2.1 ≠ g'.2.2 := by
  intro g hg g' hg'
  simp only [cps, List.mem_map] at hg hg'
  obtain ⟨bk, -, rfl⟩ := hg
  obtain ⟨bk', -, rfl⟩ := hg'
  exact ⟨G.ne_of_wcls (by simp), G.ne_of_wcls (by simp)⟩

/-- **The copy on `s₂`.** -/
theorem listFn_gCp_s₂ (p : Bits G.Pers) : Circ.listFn G.gCp (G.s₂ p) = G.s₃ p := by
  set ℓ : Bits G.Sel := p ∘ Sum.inl with hℓ
  funext v
  rw [gCp, Circ.listFn_xorLayer _ G.cps_ctrl]
  by_cases hv : ∃ j, G.progW j = v
  · obtain ⟨j, rfl⟩ := hv
    have hval : Circ.xorVal G.cps (G.s₂ p) (G.progW j) = G.pcode ℓ j := by
      apply bv_inj
      rw [Circ.bv_xorVal]
      simp only [cps, List.map_map, Function.comp_def]
      rw [Circ.sum_regPairs]
      have hprog : ∀ k : Fin G.K, (G.progW k = G.progW j) ↔ k = j := by
        intro k
        constructor
        · intro h; simpa [progW, tW] using h
        · rintro rfl; rfl
      simp only [hprog]
      rw [Finset.sum_eq_single (adrLo G.eAd (G.adrS ℓ))]
      · rw [Finset.sum_eq_single j]
        · simp only [if_true]
          show bv (decide (adrLo G.eAd (G.adrS ℓ) = adrLo G.eAd (G.adrS ℓ))) *
            bv (G.cs (ℓ ∘ Sum.inl) (adrMk G.eAd (adrHi G.eAd (G.adrS ℓ))
              (adrLo G.eAd (G.adrS ℓ))) j) = bv (G.pcode ℓ j)
          rw [decide_eq_true rfl, bv_true, one_mul, adrMk_hi_lo]
          rfl
        · intro k _ hk; rw [if_neg hk]
        · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro k _
        split_ifs
        · show bv (decide (adrLo G.eAd (G.adrS ℓ) = b)) * _ = 0
          rw [decide_eq_false (Ne.symm hb), bv_false, zero_mul]
        · rfl
      · simp
    rw [hval]
    show (false ^^ G.pcode ℓ j) = G.pcode ℓ j
    exact Bool.false_xor _
  · rw [Circ.xorVal_of_not_target]
    · rw [Bool.xor_false]
      rcases v with q | t
      · rfl
      · cases t with
        | prog j => exact absurd ⟨j, rfl⟩ hv
        | _ => rfl
    · intro g hg h
      simp only [cps, List.mem_map] at hg
      obtain ⟨bk, -, rfl⟩ := hg
      exact hv ⟨bk.2, h⟩

lemma listOp_gCp_s₂ :
    (Circ.listOp G.gCp * bemb G.s₂ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₃ := by
  rw [listOp_classical_mul_bemb G.gCp_classical]
  congr 1
  funext p
  exact G.listFn_gCp_s₂ p

lemma listOp_gCp_rev_s₃ :
    (Circ.listOp G.gCp.reverse * bemb G.s₃ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) =
      bemb G.s₂ := by
  rw [listOp_classical_mul_bemb (Circ.classical_reverse G.gCp_classical)]
  congr 1
  funext p
  rw [← G.listFn_gCp_s₂ p, Circ.listFn_reverse_apply]

/-! ### Values of `τ₃` used by the interpreter -/

lemma τ₃_prog (ℓ : Bits G.Sel) : G.τ₃ ℓ ∘ LTB.prog = G.pcode ℓ := rfl

lemma τ₃_scr (ℓ : Bits G.Sel) : G.τ₃ ℓ ∘ LTB.scr = fun _ => false := rfl

lemma τ₃_fw (ℓ : Bits G.Sel) : G.τ₃ ℓ .fw = (G.enV ℓ && G.grV ℓ) := rfl

lemma τ₃_bw (ℓ : Bits G.Sel) : G.τ₃ ℓ .bw = (G.enV ℓ && !G.grV ℓ) := rfl

lemma τ₃_cq (ℓ : Bits G.Sel) : G.τ₃ ℓ .cq = false := rfl

end LCallB

end LeafCall

end Graded
