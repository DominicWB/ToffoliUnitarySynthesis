import GradedSynthesis.Level.IInv
import GradedSynthesis.Level.IWord

/-!
# The records of an invocation at height `h + 1`

The invocation circuit `invC` (with the words `wordI`) satisfies the records of a call at height
`h + 1` (`Plan.CallRec`), given calls at height `h` for its child programs: the parent's packed
phase state is consumed by the supply, whose prepared states feed the child calls of the time
slots, and the node wrapper applies the four-scale node of the selected program in the mode of
the invocation's direction and enable.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An operator not reading a register does not read a part of it. -/
lemma readsOff_comp_of {Q S β : Type*} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
    {q : Q → ι} {s : S → Q} (hq : Function.Injective q) (hs : Function.Injective s)
    {A : Bits ι → β} (hA : ReadsOff q A) : ReadsOff (q ∘ s) A := by
  intro z v
  rw [extend_comp_eq hq hs, hA]

end Gen

section Wires

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma per_injective : Function.Injective (CallW.per : CXh l (h + 1) → IW P h Lr Lc Li Scc) :=
  fun a b hab => by simpa [CallW.per] using hab

lemma q4W_eq_per (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    q4W P h Lr Lc Li Scc x = CallW.per (eN4 h x) := rfl

/-- The position of the enable in the scratch. -/
abbrev enPos : ScN P h Lr Lc Li Scc := .inl ()

/-- **The rows of an invocation's input**, the enable aside. -/
def CondI (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
    ∀ s, s ≠ enPos P h Lr Lc Li Scc → z (CallW.sc s) = false

/-- The positions of the indicators of the full child label in the scratch. -/
def IndPos (s : ScN P h Lr Lc Li Scc) : Prop :=
  (∃ b, s = .inr (.inl b)) ∨ ∃ p, s = .inr (.inr (.inl p))

/-- **The rows after the indicator preparation.** -/
def Rows₁ (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  RoC.Good (z ∘ CallW.ro) ∧ (∀ b i, z (CallW.res b i) = false) ∧
    (∀ s, s ≠ enPos P h Lr Lc Li Scc → ¬IndPos P h Lr Lc Li Scc s → z (CallW.sc s) = false) ∧
    (∀ a b, z (gW' P h Lr Lc Li Scc (a, b)) =
      (decide (z ∘ CallW.ro ∘ RoC.yr = a) && decide (z ∘ yiCh P h Lr Lc Li Scc = b)))

lemma yiCh_ne_ind (k : Fin (Lch P h Li)) (s : ScN P h Lr Lc Li Scc) :
    yiCh P h Lr Lc Li Scc k ≠ CallW.sc s := by
  rcases yiCh_cases P h Lr Lc Li Scc k with ⟨a, ha⟩ | ⟨b, hb⟩ | hw
  · rw [ha]; simp [CallW.ro, CallW.sc]
  · rw [hb]; simp [CallW.li, CallW.sc]
  · rw [hw]; simp [waW, CallW.md, CallW.sc]

lemma yiCh_ne_res (k : Fin (Lch P h Li)) (b : Fin (nbOf (h + 1)))
    (i : Fin (P.wid (h + 1) + P.wid (h + 1))) :
    yiCh P h Lr Lc Li Scc k ≠ CallW.res b i := by
  rcases yiCh_cases P h Lr Lc Li Scc k with ⟨a, ha⟩ | ⟨c, hc⟩ | hw
  · rw [ha]; simp [CallW.ro, CallW.res]
  · rw [hc]; simp [CallW.li, CallW.res]
  · rw [hw]; simp [waW, CallW.md, CallW.res]

/-- **The rows after the preparation.** -/
lemma rows₁_of (z₀ : Bits (IW P h Lr Lc Li Scc)) (hz : CondI P h Lr Lc Li Scc z₀) :
    Rows₁ P h Lr Lc Li Scc (Circ.listFn (prepI P h Lr Lc Li Scc) z₀) := by
  obtain ⟨hG, hres, hsc⟩ := hz
  set z := Circ.listFn (prepI P h Lr Lc Li Scc) z₀ with hzdef
  have hoff : ∀ v, (∀ b, eW' P h Lr Lc Li Scc b ≠ v) → (∀ p, gW' P h Lr Lc Li Scc p ≠ v) →
      z v = z₀ v := fun v he hg => listFn_prepI_off P h Lr Lc Li Scc z₀ v he hg
  have hro : z ∘ CallW.ro = z₀ ∘ CallW.ro := funext fun r =>
    hoff _ (fun b => by simp [eW', sN, CallW.sc, CallW.ro]) (fun p => by simp [gW', sN, CallW.sc, CallW.ro])
  have hyi : z ∘ yiCh P h Lr Lc Li Scc = z₀ ∘ yiCh P h Lr Lc Li Scc := funext fun k =>
    hoff _ (fun b e => yiCh_ne_ind P h Lr Lc Li Scc k _ e.symm)
      (fun p e => yiCh_ne_ind P h Lr Lc Li Scc k _ e.symm)
  have hecl : ∀ b, z₀ (eW' P h Lr Lc Li Scc b) = false := fun b =>
    hsc _ (by simp [enPos])
  have hgcl : ∀ p, z₀ (gW' P h Lr Lc Li Scc p) = false := fun p =>
    hsc _ (by simp [enPos])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hro]; exact hG
  · intro b i
    rw [hoff _ (fun b' => by simp [eW', sN, CallW.sc, CallW.res])
      (fun p => by simp [gW', sN, CallW.sc, CallW.res])]
    exact hres b i
  · intro s hs hind
    rw [hoff _ (fun b e => hind (Or.inl ⟨b, by simpa [eW', sN, CallW.sc] using e.symm⟩))
      (fun p e => hind (Or.inr ⟨p, by simpa [gW', sN, CallW.sc] using e.symm⟩))]
    exact hsc s hs
  · intro a b
    have hR : ∀ a', z₀ (iRI P h Lr Lc Li Scc a') = decide (z₀ ∘ (CallW.ro ∘ RoC.yr) = a') :=
      fun a' => hG.1 a'
    have key := Ext.listFn_gPrep_row (prepOK_I P h Lr Lc Li Scc) z₀ hecl hgcl hR a b
    rw [show z ∘ CallW.ro ∘ RoC.yr = (z ∘ CallW.ro) ∘ RoC.yr from rfl, hro, hyi]
    exact key

end Wires

section RowsDerived

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The wires of the scratch past the enable and the indicators of the full child label. -/
abbrev dW (s : ScR P h Lc Scc) : IW P h Lr Lc Li Scc := CallW.sc (.inr (.inr (.inr s)))

lemma rows₁_deep {z : Bits (IW P h Lr Lc Li Scc)} (hz : Rows₁ P h Lr Lc Li Scc z) (s : ScR P h Lc Scc) :
    z (dW P h Lr Lc Li Scc s) = false :=
  hz.2.2.1 _ (by simp [enPos]) (by
    rintro (⟨b, hb⟩ | ⟨p, hp⟩)
    · simp at hb
    · simp at hp)

lemma chPl_roV_yr (i : Fin (2 ^ hcL l h)) (k : Fin Lr) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.yr k))) = CallW.ro (RoC.yr k) := rfl
lemma chPl_roV_yc (i : Fin (2 ^ hcL l h)) (k : Fin Lc) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.yc k))) = CallW.ro (RoC.yc k) := rfl
lemma chPl_roV_iR (i : Fin (2 ^ hcL l h)) (a : Bits (Fin Lr)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.iR a))) = CallW.ro (RoC.iR a) := rfl
lemma chPl_roV_iC (i : Fin (2 ^ hcL l h)) (c : Bits (Fin Lc)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.iC c))) = CallW.ro (RoC.iC c) := rfl
lemma chPl_roV_iG (i : Fin (2 ^ hcL l h)) (p : Bits (Fin Lr) × Bits (Fin (Lch P h Li))) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.iG p))) = gW' P h Lr Lc Li Scc p := rfl
lemma chPl_roV_wd (i : Fin (2 ^ hcL l h)) (ck : Bits (Fin Lc) × Fin (P.kr h)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.wd ck))) = cwd P h Lr Lc Li Scc ck := rfl
lemma chPl_roV_tw (i : Fin (2 ^ hcL l h)) (k : Fin (P.kr h)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.tw k))) = ctw P h Lr Lc Li Scc k := rfl
lemma chPl_roV_ax (i : Fin (2 ^ hcL l h)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      RoC.ax)) = cax P h Lr Lc Li Scc := rfl

lemma chPl_roV_yi (i : Fin (2 ^ hcL l h)) (k : Fin (Lch P h Li)) :
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)
      (RoC.yi k))) = yiCh P h Lr Lc Li Scc k := by
  induction k using Fin.addCases with
  | left m =>
    simp [RoC.yi, roV, roVf, rmI, CWg.rmC, CWg.labC, chPl, roPl, yiCh, yiM, Fin.addCases_left]
  | right u =>
    simp [RoC.yi, roV, roVf, rmI, CWg.rmC, CWg.mdC, chPl, yiCh, Fin.addCases_right]

/-- **The child calls' read-only region is good** after the preparation. -/
lemma childGood {z : Bits (IW P h Lr Lc Li Scc)} (hz : Rows₁ P h Lr Lc Li Scc z)
    (i : Fin (2 ^ hcL l h)) :
    RoC.Good (fun x => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) x)))) := by
  have hG := hz.1
  have hg := hz.2.2.2
  set Z := fun x => z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) x))) with hZ
  have eyr : Z ∘ RoC.yr = z ∘ CallW.ro ∘ RoC.yr := funext fun k => by
    simp only [hZ, Function.comp_apply, chPl_roV_yr]
  have eyc : Z ∘ RoC.yc = z ∘ CallW.ro ∘ RoC.yc := funext fun k => by
    simp only [hZ, Function.comp_apply, chPl_roV_yc]
  have eyi : Z ∘ RoC.yi = z ∘ yiCh P h Lr Lc Li Scc := funext fun k => by
    simp only [hZ, Function.comp_apply, chPl_roV_yi]
  refine ⟨fun a => ?_, fun c => ?_, fun a b => ?_, fun ck => ?_, fun k => ?_, ?_⟩
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_iR, eyr]
    exact hG.1 a
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_iC, eyc]
    exact hG.2.1 c
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_iG, eyr, eyi]
    exact hg a b
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_wd]
    exact rows₁_deep P h Lr Lc Li Scc hz _
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_tw]
    exact rows₁_deep P h Lr Lc Li Scc hz _
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = _
    rw [chPl_roV_ax]
    exact rows₁_deep P h Lr Lc Li Scc hz _

end RowsDerived

section RowsDerived2

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma coreOK_of {z : Bits (IW P h Lr Lc Li Scc)} (hz : Rows₁ P h Lr Lc Li Scc z) :
    CoreOK P h Lr Lc Li Scc z := by
  refine ⟨fun i => ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun m => ?_⟩, fun d => ⟨?_, ?_, ?_⟩⟩,
    fun m => rows₁_deep P h Lr Lc Li Scc hz _⟩
  · exact rows₁_deep P h Lr Lc Li Scc hz _
  · exact rows₁_deep P h Lr Lc Li Scc hz _
  · exact rows₁_deep P h Lr Lc Li Scc hz _
  · exact rows₁_deep P h Lr Lc Li Scc hz _
  · exact childGood P h Lr Lc Li Scc hz i
  · intro b k
    exact rows₁_deep P h Lr Lc Li Scc hz _
  · intro s'
    exact rows₁_deep P h Lr Lc Li Scc hz _

lemma wdGood_of {z : Bits (IW P h Lr Lc Li Scc)} (hz : Rows₁ P h Lr Lc Li Scc z) :
    WdGood P h Lr Lc Li Scc z :=
  ⟨fun c => hz.1.2.1 c, hz.2.2.2, fun _ => rows₁_deep P h Lr Lc Li Scc hz _,
    rows₁_deep P h Lr Lc Li Scc hz _, fun _ => rows₁_deep P h Lr Lc Li Scc hz _,
    fun _ => rows₁_deep P h Lr Lc Li Scc hz _, fun _ => rows₁_deep P h Lr Lc Li Scc hz _⟩

lemma supRows_of {z : Bits (IW P h Lr Lc Li Scc)} (hz : Rows₁ P h Lr Lc Li Scc z) :
    RoC.Good (z ∘ CallW.ro) ∧ (∀ i, z (rW P h Lr Lc Li Scc i) = false) ∧
      ∀ x, z (sup P h Lr Lc Li Scc x) = false :=
  ⟨hz.1, fun _ => hz.2.1 _ _, fun _ => rows₁_deep P h Lr Lc Li Scc hz _⟩

end RowsDerived2

section Comm

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The wires of the indicators of the full child label. -/
def IndW (v : IW P h Lr Lc Li Scc) : Prop :=
  (∃ b, eW' P h Lr Lc Li Scc b = v) ∨ ∃ p, gW' P h Lr Lc Li Scc p = v

lemma pres_prepI : Supply.Pres (Circ.listOp (prepI P h Lr Lc Li Scc)) (IndW P h Lr Lc Li Scc) :=
  pres_listOp_classical (prepI_classical P h Lr Lc Li Scc) fun z v hv =>
    listFn_prepI_off P h Lr Lc Li Scc z v (fun b e => hv (Or.inl ⟨b, e⟩))
      (fun p e => hv (Or.inr ⟨p, e⟩))

/-- The wires the preparation acts on. -/
lemma frame_prepI : Circ.Frame (prepI P h Lr Lc Li Scc) fun v =>
    (∃ i, yiCh P h Lr Lc Li Scc i = v) ∨ (∃ a, iRI P h Lr Lc Li Scc a = v) ∨
      (∃ b, eW' P h Lr Lc Li Scc b = v) ∨ ∃ p, gW' P h Lr Lc Li Scc p = v :=
  Ext.frame_gPrep _ _ _ _

/-- **The preparation commutes with the parent's pending state.** -/
lemma comm_prepI_pend (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (Circ.listOp (prepI P h Lr Lc Li Scc))
      (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc)) := by
  refine comm_pendAll (pres_prepI P h Lr Lc Li Scc) _ _ _ ?_ ?_ ?_
  · rintro i (⟨b, hb⟩ | ⟨p, hp⟩)
    · simp [eW', sN, CallW.sc, CallW.ro] at hb
    · simp [gW', sN, CallW.sc, CallW.ro] at hp
  · rintro b i (⟨b', hb⟩ | ⟨p, hp⟩)
    · simp [eW', sN, CallW.sc, CallW.res] at hb
    · simp [gW', sN, CallW.sc, CallW.res] at hp
  · intro b
    refine Parity.listOp_comm_of_disjoint (frame_prepI P h Lr Lc Li Scc) (Parity.frame_hReg _) ?_
    rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩ | ⟨b', rfl⟩ | ⟨p, rfl⟩) ⟨k, hk⟩
    · exact yiCh_ne_res P h Lr Lc Li Scc i b k hk.symm
    · simp [iRI, CallW.ro, CallW.res] at hk
    · simp [eW', sN, CallW.sc, CallW.res] at hk
    · simp [gW', sN, CallW.sc, CallW.res] at hk

end Comm

section Comm2

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma md_ne_enW (k : Fin 2) : (CallW.md k : IW P h Lr Lc Li Scc) ≠ enW P h Lr Lc Li Scc := by
  simp [CallW.md, enW, sN, CallW.sc]

lemma frame_enG : Circ.Frame (enG (CallW.md : Fin 2 → IW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc))
    fun v => v = CallW.md 0 ∨ v = CallW.md 1 ∨ v = enW P h Lr Lc Li Scc := by
  intro g hg w hw
  simp only [enG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil,
    or_false] at hw <;> rcases hw with rfl | rfl <;> simp

/-- **The enable computation commutes with the parent's pending state.** -/
lemma comm_enF_pend (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (mono (enF (CallW.md : Fin 2 → IW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc))
      (fun _ => (1 : ℂ))) (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc)) := by
  have h0 := md_ne_enW P h Lr Lc Li Scc 0
  have h1 := md_ne_enW P h Lr Lc Li Scc 1
  rw [← listOp_enG h0 h1]
  refine comm_pendAll (U := fun v => v = enW P h Lr Lc Li Scc)
    (pres_listOp_classical classical_enG fun z v hv => by
      rw [listFn_enG h0 h1, enF_apply_ne hv]) _ _ _ ?_ ?_ ?_
  · intro i hi
    simp [enW, sN, CallW.sc, CallW.ro] at hi
  · intro b i hi
    simp [enW, sN, CallW.sc, CallW.res] at hi
  · intro b
    refine Parity.listOp_comm_of_disjoint (frame_enG P h Lr Lc Li Scc) (Parity.frame_hReg _) ?_
    rintro v (rfl | rfl | rfl) ⟨k, hk⟩ <;> simp [CallW.md, enW, sN, CallW.sc, CallW.res] at hk

/-- **A register-local operator on the persistent wires reading no indicator commutes with the
preparation.** -/
lemma comm_blk_prepI {Q : Type} [Fintype Q] [DecidableEq Q] {q : Q → IW P h Lr Lc Li Scc}
    (hq : Function.Injective q) (hqp : ∀ x, ∃ y, q x = CallW.per y)
    (X : Bits (IW P h Lr Lc Li Scc) → Op Q)
    (hX : ∀ z, X (Circ.listFn (prepI P h Lr Lc Li Scc) z) = X z) :
    Commute (blk q X) (Circ.listOp (prepI P h Lr Lc Li Scc)) := by
  have hoff : OffQ q (Circ.listFn (prepI P h Lr Lc Li Scc)) := by
    refine offQ_listFn _ fun g hg w hw => ?_
    rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := hqp a
    rcases frame_prepI P h Lr Lc Li Scc g hg _ hw with ⟨i, hi⟩ | ⟨a', ha⟩ | ⟨b, hb⟩ | ⟨p, hp⟩
    · rw [hy] at hi
      rcases yiCh_cases P h Lr Lc Li Scc i with ⟨c, hc⟩ | ⟨c, hc⟩ | hc <;> rw [hc] at hi <;>
        simp [CallW.ro, CallW.li, waW, CallW.md, CallW.per] at hi
    · rw [hy] at ha; simp [iRI, CallW.ro, CallW.per] at ha
    · rw [hy] at hb; simp [eW', sN, CallW.sc, CallW.per] at hb
    · rw [hy] at hp; simp [gW', sN, CallW.sc, CallW.per] at hp
  show blk q X * Circ.listOp _ = Circ.listOp _ * blk q X
  rw [Circ.listOp_classical _ (prepI_classical P h Lr Lc Li Scc),
    blk_mul_mono hq hoff (fun _ _ => rfl) X]
  congr 2
  funext z
  exact hX z

end Comm2

section Comm3

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The product of the prepared pending states of all slots. -/
noncomputable abbrev PinI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) : Op (IW P h Lr Lc Li Scc) :=
  ((lI (l := l) h).map (pendS P hl h Lr Lc Li Scc desc)).prod

lemma pres_PinI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Supply.Pres (PinI P hl h Lr Lc Li Scc desc) (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) :=
  Level.pres_list_prod _ fun X hX => by
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hX
    exact pres_mono' (pres_pendS P hl h Lr Lc Li Scc desc cd) fun v ⟨β, hβ⟩ => ⟨cd.1, cd.2, β, hβ⟩

/-- **A register-local operator on persistent wires commutes with the prepared pending states**
when it does not read the destination pairs. -/
lemma commute_per_PinI {Q : Type} [Fintype Q] [DecidableEq Q] {q : Q → IW P h Lr Lc Li Scc}
    (hq : Function.Injective q) (hqp : ∀ x, ∃ y, q x = CallW.per y)
    (desc : P.DescF (F := F) (h + 1) Lr Lc Li) {A : Bits (IW P h Lr Lc Li Scc) → Op Q}
    (hAq : ReadsOff q A) (hAy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) A) :
    Commute (PinI P hl h Lr Lc Li Scc desc) (blk q A) := by
  refine (Commute.list_prod_right _ _ fun X hX => ?_).symm
  obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hX
  show Commute _ (pendOf (chLab P h Lr Lc Li Scc) ((ulay P h Lr Lc Li Scc).W.yW cd.1 cd.2) _)
  refine commute_blk_pendOf hq hAq _ _ _ (fun k a e => ?_) (fun k a e => ?_) ?_
  · obtain ⟨y, hy⟩ := hqp a
    exact chLab_ne_per P h Lr Lc Li Scc k y (e.trans hy)
  · obtain ⟨y, hy⟩ := hqp a
    exact yI_ne_per P h Lr Lc Li Scc _ _ _ y (e.trans hy)
  · exact hAy.mono fun v ⟨β, hβ⟩ => ⟨cd.1, cd.2, β, hβ⟩

lemma q4W_per (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    ∃ y, q4W P h Lr Lc Li Scc x = CallW.per y := ⟨_, rfl⟩

lemma qI_per (x : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    ∃ y, qI P h Lr Lc Li Scc x = CallW.per y := ⟨_, rfl⟩

/-- The node's Hadamards commute with the prepared states. -/
lemma comm_PinI_hSel (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (PinI P hl h Lr Lc Li Scc desc)
      (liftOp (nlI P h Lr Lc Li Scc).q4 (HcG 4 (Unit ⊕ NW (hcL l h) (jcL l h) (CWt l h) (CDt l h)))) := by
  show Commute _ (liftOp (q4W P h Lr Lc Li Scc) _)
  rw [liftOp_eq_blk (q4W_injective P h Lr Lc Li Scc)]
  exact commute_per_PinI P hl h Lr Lc Li Scc (q4W_injective P h Lr Lc Li Scc)
    (q4W_per P h Lr Lc Li Scc) desc (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The grade step commutes with the prepared states. -/
lemma comm_PinI_gPre (desc : P.DescF (F := F) (h + 1) Lr Lc Li) :
    Commute (PinI P hl h Lr Lc Li Scc desc)
      (mono (grPreFn (nlI P h Lr Lc Li Scc).wa (nlI P h Lr Lc Li Scc).we
        (qN (nlI P h Lr Lc Li Scc).q4 Prog.gN))
        (grPrePh (nlI P h Lr Lc Li Scc).wa (nlI P h Lr Lc Li Scc).we
          (qN (nlI P h Lr Lc Li Scc).q4 Prog.gN))) := by
  rw [← blk_gPre (nlI_OK P h Lr Lc Li Scc).qN_inj]
  have hwa : ∀ x, qI P h Lr Lc Li Scc x ≠ waW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [waW, CallW.md, CallW.per])
  have hwe : ∀ x, qI P h Lr Lc Li Scc x ≠ enW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [enW, sN, CallW.sc, CallW.per])
  refine commute_per_PinI P hl h Lr Lc Li Scc (qI_injective P h Lr Lc Li Scc)
    (qI_per P h Lr Lc Li Scc) desc ?_ ?_
  · intro z v
    have e1 : Function.extend (qI P h Lr Lc Li Scc) v z (waW P h Lr Lc Li Scc) =
        z (waW P h Lr Lc Li Scc) := readsOff_wire hwa z v
    have e2 : Function.extend (qI P h Lr Lc Li Scc) v z (enW P h Lr Lc Li Scc) =
        z (enW P h Lr Lc Li Scc) := readsOff_wire hwe z v
    show gPre _ _ = gPre _ _
    rw [show (nlI P h Lr Lc Li Scc).wa = waW P h Lr Lc Li Scc from rfl,
      show (nlI P h Lr Lc Li Scc).we = enW P h Lr Lc Li Scc from rfl, e1, e2]
  · intro z z' hzz
    have e1 : z (waW P h Lr Lc Li Scc) = z' (waW P h Lr Lc Li Scc) :=
      hzz _ fun ⟨c, d, β, e⟩ => waW_ne_yI P h Lr Lc Li Scc c d β e.symm
    have e2 : z (enW P h Lr Lc Li Scc) = z' (enW P h Lr Lc Li Scc) :=
      hzz _ fun ⟨c, d, β, e⟩ => enW_ne_yI P h Lr Lc Li Scc c d β e.symm
    show gPre _ _ = gPre _ _
    rw [show (nlI P h Lr Lc Li Scc).wa = waW P h Lr Lc Li Scc from rfl,
      show (nlI P h Lr Lc Li Scc).we = enW P h Lr Lc Li Scc from rfl, e1, e2]

/-- The prepared states keep every row condition that reads no destination pair. -/
lemma supp_PinI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) {Pr : Bits (IW P h Lr Lc Li Scc) → Prop}
    (hPr : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) Pr) {Kc : Type}
    (X : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ) (hX : ∀ z k, X z k ≠ 0 → Pr z) :
    ∀ z k, (PinI P hl h Lr Lc Li Scc desc * X) z k ≠ 0 → Pr z :=
  supp_mul_of_pres (pres_PinI P hl h Lr Lc Li Scc desc) hPr hX

end Comm3

section Comm4

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma nodeD_congr (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    {z z' : Bits (IW P h Lr Lc Li Scc)} (hro : ∀ r, z (CallW.ro r) = z' (CallW.ro r))
    (hli : ∀ b, z (CallW.li b) = z' (CallW.li b)) :
    nodeD P h Lr Lc Li Scc desc z = nodeD P h Lr Lc Li Scc desc z' :=
  ndI_congr P h Lr Lc Li Scc desc hro hli

lemma indep_yI_nodeD (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) {β : Type*}
    (f : FDesc (walshFam l) (h + 1) → β) :
    Parity.Indep (fun v => ∃ c d β', yI P h Lr Lc Li Scc c d β' = v)
      (fun z => f (nodeD P h Lr Lc Li Scc desc z)) := by
  intro z z' hzz
  show f _ = f _
  rw [nodeD_congr P h Lr Lc Li Scc desc (z := z) (z' := z')
    (fun r => hzz _ fun ⟨c, d, β', e⟩ => by simp [yI, sup, sN, CallW.sc, CallW.ro] at e)
    (fun b => hzz _ fun ⟨c, d, β', e⟩ => by simp [yI, sup, sN, CallW.sc, CallW.li] at e)]

/-- The first word commutes with the prepared states. -/
lemma comm_PinI_word₁ (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) :
    Commute (PinI P hl h Lr Lc Li Scc desc)
      (blk (qN (nlI P h Lr Lc Li Scc).q4) ((nlI P h Lr Lc Li Scc).word₁
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1)
        (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2))) := by
  have hwa : ∀ x, qI P h Lr Lc Li Scc x ≠ waW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [waW, CallW.md, CallW.per])
  have hwe : ∀ x, qI P h Lr Lc Li Scc x ≠ enW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [enW, sN, CallW.sc, CallW.per])
  have hR : ∀ {β : Type} (f : FDesc (walshFam l) (h + 1) → β),
      ReadsOff (qI P h Lr Lc Li Scc) (fun z => f (nodeD P h Lr Lc Li Scc desc z)) := by
    intro β f
    have := readsOff_comp_of (s := fun v : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h) =>
      (Sum.inr (Sum.inr v) : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)))
      (q4W_injective P h Lr Lc Li Scc) (fun a b hab => by simpa using hab)
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc f)
    exact this
  refine commute_per_PinI P hl h Lr Lc Li Scc (qI_injective P h Lr Lc Li Scc)
    (qI_per P h Lr Lc Li Scc) desc ?_ ?_
  · intro z v
    have e1 : Function.extend (qI P h Lr Lc Li Scc) v z (waW P h Lr Lc Li Scc) =
        z (waW P h Lr Lc Li Scc) := readsOff_wire hwa z v
    have e2 : Function.extend (qI P h Lr Lc Li Scc) v z (enW P h Lr Lc Li Scc) =
        z (enW P h Lr Lc Li Scc) := readsOff_wire hwe z v
    have e3 := hR (fun x => (walshFam l).V h x.1.1) z v
    have e4 := hR (fun x => (walshFam l).V h x.1.2) z v
    simp only at e3 e4
    show (if _ then _ else _) = (if _ then _ else _)
    simp only [show (nlI P h Lr Lc Li Scc).wa = waW P h Lr Lc Li Scc from rfl,
      show (nlI P h Lr Lc Li Scc).we = enW P h Lr Lc Li Scc from rfl, e1, e2, e3, e4]
  · intro z z' hzz
    have e1 : z (waW P h Lr Lc Li Scc) = z' (waW P h Lr Lc Li Scc) :=
      hzz _ fun ⟨c, d, β, e⟩ => waW_ne_yI P h Lr Lc Li Scc c d β e.symm
    have e2 : z (enW P h Lr Lc Li Scc) = z' (enW P h Lr Lc Li Scc) :=
      hzz _ fun ⟨c, d, β, e⟩ => enW_ne_yI P h Lr Lc Li Scc c d β e.symm
    have e3 := indep_yI_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.1) z z' hzz
    have e4 := indep_yI_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.2) z z' hzz
    simp only at e3 e4
    show (if _ then _ else _) = (if _ then _ else _)
    simp only [show (nlI P h Lr Lc Li Scc).wa = waW P h Lr Lc Li Scc from rfl,
      show (nlI P h Lr Lc Li Scc).we = enW P h Lr Lc Li Scc from rfl, e1, e2, e3, e4]

/-- The conditions of the core do not read the node's wires. -/
lemma indep_CoreOK : Parity.Indep (nlI P h Lr Lc Li Scc).inQ (CoreOK P h Lr Lc Li Scc) := by
  have hnq : ∀ {v : IW P h Lr Lc Li Scc}, (∀ y, v ≠ CallW.per y) → ¬(nlI P h Lr Lc Li Scc).inQ v :=
    fun hv ⟨x, hx⟩ => hv _ hx.symm
  intro z z' hzz
  have h1 : ∀ i, AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z ∘ chPl P h Lr Lc Li Scc i) =
      AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z' ∘ chPl P h Lr Lc Li Scc i) :=
    fun i => indep_admI P h Lr Lc Li Scc i
      (fun r => hnq fun y e => roPl_ne_per P h Lr Lc Li Scc r y e)
      (hnq fun y => by simp [waW, CallW.md, CallW.per])
      (fun x => hnq fun y => by simp [pcW, sN, CallW.sc, CallW.per])
      (fun x => hnq fun y => by simp [chW, sN, CallW.sc, CallW.per])
      (fun b d k => hnq fun y e => yI_ne_per P h Lr Lc Li Scc _ _ _ y e) z z' hzz
  have h2 : ∀ m, z (tsW P h Lr Lc Li Scc m) = z' (tsW P h Lr Lc Li Scc m) := fun m =>
    hzz _ (hnq fun y => by simp [tsW, sN, CallW.sc, CallW.per])
  unfold CoreOK
  simp only [h1, h2]

end Comm4

section Main

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma wts_one (γ : List ℝ) : NodeLay.wts [1] γ [1] = γ := by
  unfold NodeLay.wts
  rw [flatMap_one_map]
  simp

/-- **The node wrapper's operator is the selected program's operator** on the persistent
wires. -/
lemma blk_node_eq_callUd (hhk : h ≤ kk l) (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) :
    blk (nlI P h Lr Lc Li Scc).q4 (fun z => execOp (nodeG4 (UI P hl h Lr Lc Li Scc desc z)
        ((fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1) z)
        ((fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2) z))
        (z (nlI P h Lr Lc Li Scc).wa) (z (nlI P h Lr Lc Li Scc).we)) =
      blk CallW.per (fun z => execOp (P.callUd hl desc (z ∘ Sum.inl)) (z (CallW.md 1))
        (z (enW P h Lr Lc Li Scc))) := by
  show blk (CallW.per ∘ ⇑(eN4 h)) _ = _
  rw [← blk_liftOp (per_injective P h Lr Lc Li Scc) (eN4 h).injective]
  refine congrArg _ (funext fun z => ?_)
  rw [← execOp_liftOp (eN4 h).injective]
  rfl

/-- **The records of an invocation at height `h + 1`.** Given calls at height `h` for the child
programs of every time slot, the invocation circuit (with the basis words `wordI`) takes the
parent's packed phase state to the selected program of height `h + 1` in the mode of its mode
wires, with the records `teleWeights (A_{h+1})`. -/
theorem callRec_invC (hh : h ≤ P.top) (hhk : h ≤ kk l)
    (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))) :
    P.CallRec hl desc (invC P hl h Lr Lc Li Scc hh desc cs hcs
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1))
      (teleWeights (P.A (h + 1))) := by
  intro Kc _ _ E hE
  have h0 := md_ne_enW P h Lr Lc Li Scc 0
  have h1 := md_ne_enW P h Lr Lc Li Scc 1
  have hq0 : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ CallW.md 0 := fun x => by
    simp [CallW.per, CallW.md]
  have hq1 : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ CallW.md 1 := fun x => by
    simp [CallW.per, CallW.md]
  have hqe : ∀ x, (CallW.per x : IW P h Lr Lc Li Scc) ≠ enW P h Lr Lc Li Scc := fun x => by
    simp [CallW.per, enW, sN, CallW.sc]
  have hA : ∀ z, P.callUd hl desc (enF CallW.md (enW P h Lr Lc Li Scc) z ∘ Sum.inl) =
      P.callUd hl desc (z ∘ Sum.inl) := by
    intro z
    have e : enF CallW.md (enW P h Lr Lc Li Scc) z ∘ Sum.inl = z ∘ Sum.inl :=
      funext fun x => enF_apply_ne (by rcases x with x | x <;> simp [enW, sN, CallW.sc])
    rw [e]
  have hCond : ∀ z, CondI P h Lr Lc Li Scc z →
      CondI P h Lr Lc Li Scc (enF CallW.md (enW P h Lr Lc Li Scc) z) := by
    rintro z ⟨hG, hres, hsc⟩
    refine ⟨?_, fun b i => ?_, fun s hs => ?_⟩
    · have e : enF CallW.md (enW P h Lr Lc Li Scc) z ∘ CallW.ro = z ∘ CallW.ro :=
        funext fun r => enF_apply_ne (by simp [CallW.ro, enW, sN, CallW.sc])
      rw [e]; exact hG
    · rw [enF_apply_ne (by simp [CallW.res, enW, sN, CallW.sc])]; exact hres b i
    · rw [enF_apply_ne (by simpa [enW, sN, CallW.sc] using hs)]; exact hsc s hs
  unfold invC
  refine records_modeC (per_injective P h Lr Lc Li Scc) h0 h1 hq0 hq1 hqe
    (fun z => P.callUd hl desc (z ∘ Sum.inl)) hA (bodyI P hl h Lr Lc Li Scc hh desc cs hcs
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1))
    (pendAll (CallW.ro ∘ RoC.labO) CallW.res (P.callF hl desc))
    (comm_enF_pend P hl h Lr Lc Li Scc desc).eq.symm (CondI P h Lr Lc Li Scc) hCond
    (teleWeights (P.A (h + 1))) ?_ E ?_
  · intro E' hE'
    unfold bodyI
    apply RecordsAre.ofList_seq
    rw [← Matrix.mul_assoc, (comm_prepI_pend P hl h Lr Lc Li Scc desc).eq, Matrix.mul_assoc]
    set E₁ := Circ.listOp (prepI P h Lr Lc Li Scc) * E' with hE₁def
    have hE₁ : ∀ z k, E₁ z k ≠ 0 → Rows₁ P h Lr Lc Li Scc z := by
      intro z k hz
      obtain ⟨z₀, rfl, hz₀⟩ := supp_classical (prepI_classical P h Lr Lc Li Scc) hz
      exact rows₁_of P h Lr Lc Li Scc z₀ (hE' z₀ k hz₀).1
    have hsup := records_supStage P hl h Lr Lc Li Scc desc E₁
      (fun z k hz => supRows_of P h Lr Lc Li Scc (hE₁ z k hz))
    have hyW : ∀ {Pr : Bits (IW P h Lr Lc Li Scc) → Prop}, Parity.Indep
        (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) Pr → ∀ X : Matrix _ Kc ℂ,
        (∀ z k, X z k ≠ 0 → Pr z) → ∀ z k, (PinI P hl h Lr Lc Li Scc desc * X) z k ≠ 0 → Pr z :=
      fun hPr X hX => supp_PinI P hl h Lr Lc Li Scc desc hPr X hX
    have hWy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
        (WdGood P h Lr Lc Li Scc) := by
      refine indep_WdGood_of P h Lr Lc Li Scc ?_
      rintro v ⟨c, d, β, rfl⟩ hv
      simp only [WdWire, RdWire, yI, sup, CallW.ro, CallW.li, waW, CallW.md, gW', swd, sax, wμ, wsd,
        wsc, sN, CallW.sc] at hv
      simp at hv
    have hGy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
        (fun z : Bits (IW P h Lr Lc Li Scc) => ∀ i, z ((nlI P h Lr Lc Li Scc).anG i) = false) := by
      intro z z' hzz
      have e : ∀ i, z ((nlI P h Lr Lc Li Scc).anG i) = z' ((nlI P h Lr Lc Li Scc).anG i) :=
        fun i => hzz _ fun ⟨c, d, β, e⟩ => by simp [nlI, anGW, yI, sup, sN, CallW.sc] at e
      simp only [e]
    have hnode := records_nodeC (nlI_OK P h Lr Lc Li Scc) (UI P hl h Lr Lc Li Scc desc)
      (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.1)
      (fun z => (walshFam l).V h (nodeD P h Lr Lc Li Scc desc z).1.2)
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc
        (fun x p r => decU hl h (x.2 (encBL hl h p, encBL hl h r))))
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.1))
      (readsOff_comp_nodeD P h Lr Lc Li Scc desc (fun x => (walshFam l).V h x.1.2))
      (coreI P hl h Lr Lc Li Scc hh desc cs hcs)
      (wordI P hl h hhk Lr Lc Li Scc desc 0) (wordI P hl h hhk Lr Lc Li Scc desc 1)
      (PinI P hl h Lr Lc Li Scc desc) (CoreOK P h Lr Lc Li Scc) (WdGood P h Lr Lc Li Scc)
      (WdGood P h Lr Lc Li Scc) (teleWeights (3 * P.A h * 2 ^ hcL l h)) [1] [1]
      (fun X hX => records_coreI P hl h Lr Lc Li Scc hh desc cs hcs X hX)
      (fun X hX => records_wordI₁ P hl h hhk Lr Lc Li Scc desc X hX)
      (fun X hX => records_wordI₂ P hl h hhk Lr Lc Li Scc desc X hX)
      (indep_CoreOK P h Lr Lc Li Scc) (indep_WdGood P h Lr Lc Li Scc)
      (indep_WdGood P h Lr Lc Li Scc) (fun X hX => hyW hWy X hX) (fun X hX => hyW hGy X hX)
      (comm_PinI_hSel P hl h Lr Lc Li Scc desc) (comm_PinI_word₁ P hl h Lr Lc Li Scc desc)
      (comm_PinI_gPre P hl h Lr Lc Li Scc desc) E₁
      (fun z k hz => ⟨coreOK_of P h Lr Lc Li Scc (hE₁ z k hz), wdGood_of P h Lr Lc Li Scc (hE₁ z k hz),
        wdGood_of P h Lr Lc Li Scc (hE₁ z k hz), fun i => rows₁_deep P h Lr Lc Li Scc (hE₁ z k hz) _,
        fun i => rows₁_deep P h Lr Lc Li Scc (hE₁ z k hz) _⟩)
    have hnode2 := Parity.RecordsAre.seq_ofList (gs := (prepI P h Lr Lc Li Scc).reverse) hnode
    have hall := hsup.seq hnode2
    rw [wts_one] at hall
    have hw : ((teleWeights (P.wid (h + 1))).flatMap fun g =>
        (teleWeights (3 * P.A h * 2 ^ hcL l h)).map (· * g)) = teleWeights (P.A (h + 1)) := by
      rw [teleWeights_seq]
      rfl
    rw [hw] at hall
    refine hall.congr_out ?_
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, blk_node_eq_callUd P hl h Lr Lc Li Scc hhk desc,
      hE₁def, ← Matrix.mul_assoc _ (Circ.listOp _) E',
      (comm_blk_prepI P h Lr Lc Li Scc (per_injective P h Lr Lc Li Scc) (fun x => ⟨x, rfl⟩) _
        ?_).eq, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      listOp_rev_mul_self (prepI_classical P h Lr Lc Li Scc), Matrix.one_mul]
    intro z
    have hro : Circ.listFn (prepI P h Lr Lc Li Scc) z ∘ Sum.inl = z ∘ Sum.inl := by
      funext x
      exact listFn_prepI_off P h Lr Lc Li Scc z _
        (fun b => by rcases x with x | x <;> simp [eW', sN, CallW.sc])
        (fun p => by rcases x with x | x <;> simp [gW', sN, CallW.sc])
    have hmd : Circ.listFn (prepI P h Lr Lc Li Scc) z (CallW.md 1) = z (CallW.md 1) :=
      listFn_prepI_off P h Lr Lc Li Scc z _ (fun b => by simp [eW', sN, CallW.sc, CallW.md])
        (fun p => by simp [gW', sN, CallW.sc, CallW.md])
    have hen : Circ.listFn (prepI P h Lr Lc Li Scc) z (enW P h Lr Lc Li Scc) =
        z (enW P h Lr Lc Li Scc) :=
      listFn_prepI_off P h Lr Lc Li Scc z _ (fun b => by simp [eW', enW, sN, CallW.sc])
        (fun p => by simp [gW', enW, sN, CallW.sc])
    simp only [hro, hmd, hen]
  · intro z k hz
    obtain ⟨hG, hres, hsc⟩ := hE z k hz
    exact ⟨⟨hG, hres, fun s _ => hsc s⟩, hsc _⟩

end Main

end Level

end Graded
