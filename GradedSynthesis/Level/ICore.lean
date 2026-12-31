import GradedSynthesis.Level.ICommute

/-!
# The timestamped product of an invocation

The core of an invocation at height `h + 1` runs its time slots in order, each with the
timestamp transpositions around its colour circuit (`Level.tsMember`): slot `i` consumes the
pending states the supply prepared on its destination pairs and applies the piece of colour
`colF i` forward or `colF i.rev` in the adjoint. By `records_tsChain`, the chain takes the
product of all prepared states (in the chronological order `lI`) to the timestamped product of
the node's pieces, `NodeLay.coreF`, which is the operator `records_nodeC` expects.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour Node Logical TsCirc

section Wires

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- The node's wires of the invocation (timestamp, work and data of the node). -/
noncomputable abbrev qI : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h) → IW P h Lr Lc Li Scc :=
  qN (nlI P h Lr Lc Li Scc).q4

lemma qI_eq (x : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h)) :
    qI P h Lr Lc Li Scc x = CallW.per (eN4 h (.inr (.inr x))) := rfl

lemma qI_injective : Function.Injective (qI P h Lr Lc Li Scc) :=
  (nlI_OK P h Lr Lc Li Scc).qN_inj

/-- A wire which is not persistent is no node wire. -/
lemma qI_ne {v : IW P h Lr Lc Li Scc} (hv : ∀ y, v ≠ CallW.per y)
    (x : NW (hcL l h) (jcL l h) (CWt l h) (CDt l h)) : qI P h Lr Lc Li Scc x ≠ v :=
  fun e => hv _ e.symm

lemma tsW_injective : Function.Injective (tsW P h Lr Lc Li Scc) := by
  intro a b hab
  simpa [tsW, sN, CallW.sc] using hab

/-- The wires of the timestamp transpositions are distinct. -/
lemma disjI : Disj (qI P h Lr Lc Li Scc ∘ Sum.inl) (qI P h Lr Lc Li Scc ∘ Sum.inr ∘ Sum.inl)
    (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc) (tsW P h Lr Lc Li Scc) where
  ts_inj := (qI_injective P h Lr Lc Li Scc).comp Sum.inl_injective
  anc_inj := tsW_injective P h Lr Lc Li Scc
  ts_wk := fun a b hab => by
    have := qI_injective P h Lr Lc Li Scc hab
    simp at this
  ts_wa := fun a => qI_ne P h Lr Lc Li Scc (fun y => by simp [waW, CallW.md, CallW.per]) _
  ts_we := fun a => qI_ne P h Lr Lc Li Scc (fun y => by simp [enW, sN, CallW.sc, CallW.per]) _
  ts_anc := fun a k => qI_ne P h Lr Lc Li Scc (fun y => by simp [tsW, sN, CallW.sc, CallW.per]) _
  wk_anc := fun a k => qI_ne P h Lr Lc Li Scc (fun y => by simp [tsW, sN, CallW.sc, CallW.per]) _
  wa_anc := fun k => by simp [waW, tsW, sN, CallW.md, CallW.sc]
  we_anc := fun k => by simp [enW, tsW, sN, CallW.sc]

end Wires

section AdmEq

variable {Ro : Type} [Fintype Ro] [DecidableEq Ro] {hc jc : ℕ} {CW CD Sc : Type} [Fintype CW]
  [DecidableEq CW] [Fintype CD] [DecidableEq CD] [Fintype Sc] [DecidableEq Sc] {nb wr : ℕ}
  {Rc : Type}

/-- **The admissibility of a colour's calls reads only** its computed bits, the calls' modes,
scratch and resources, and the placed read-only region. -/
lemma admG_eq_of_agree (Good : Bits Rc → Prop) (ro : Rc ↪ Ro ⊕ Fin 2)
    {Z Z' : Bits (CWg Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW))}
    (h1 : ∀ v, Z (CWg.l1C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v) =
      Z' (CWg.l1C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v))
    (h2 : ∀ v, Z (CWg.l2C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v) =
      Z' (CWg.l2C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v))
    (h3 : ∀ v, Z (CWg.l3C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v) =
      Z' (CWg.l3C Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) v))
    (h4 : ∀ m, Z (CWg.muC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) m) =
      Z' (CWg.muC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) m))
    (hsc : ∀ s, Z (CWg.scC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) s) =
      Z' (CWg.scC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) s))
    (hres : ∀ d b k, Z (CWg.resC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) d b k) =
      Z' (CWg.resC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) d b k))
    (hrm : ∀ x, Z (CWg.rmC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) (ro x)) =
      Z' (CWg.rmC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) (ro x))) :
    AdmG Good ro Z = AdmG Good ro Z' := by
  have hg : (fun i => Z (CWg.rmC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) (ro i))) =
      (fun i => Z' (CWg.rmC Ro hc jc CW CD Sc nb wr 23 (2 * hc) (nWg hc jc CW) (ro i))) :=
    funext hrm
  unfold AdmG CWg.CleanA CWg.AdmD
  simp only [h1, h2, h3, h4, hsc, hres, hg]

end AdmEq

section AdmI

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma roVf_inr {Lm Kr : ℕ} (k : RoC Lr Lc (Lm + 1) Kr) (m : Fin 2) (hk : roVf Lr Lc Lm Kr k = .inr m) :
    m = 0 := by
  rcases k with ((k | k | k) | x)
  · simp [roVf] at hk
  · simp [roVf] at hk
  · induction k using Fin.addCases with
    | left k => simp [roVf, Fin.addCases_left] at hk
    | right k => simp [roVf, Fin.addCases_right] at hk; exact hk.symm
  · simp [roVf] at hk

/-- **The placed read-only region of a slot's calls**: the colour's read-only wires or the
invocation's direction. -/
lemma chPl_rmV (i : Fin (2 ^ hcL l h)) (k : RoC Lr Lc (Lch P h Li) (P.kr h)) :
    (∃ r, chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc
      (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) k)) = roPl P h Lr Lc Li Scc r) ∨
    chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h) k)) =
      waW P h Lr Lc Li Scc := by
  rcases hk : roVf Lr Lc (Li + P.Lin (h + 1)) (P.kr h) k with r | m
  · left
    refine ⟨r, ?_⟩
    show chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roVf Lr Lc (Li + P.Lin (h + 1)) (P.kr h) k)) = _
    rw [hk]
    rfl
  · right
    have hm := roVf_inr Lr Lc k m hk
    subst hm
    show chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc (roVf Lr Lc (Li + P.Lin (h + 1)) (P.kr h) k)) = _
    rw [hk]
    rfl

/-- **The admissibility of a slot's calls does not read** the wires of `U` when `U` avoids the
read-only wires of the colour, the direction, the shared registers, the child scratch and the
slot's own destination pairs. -/
lemma indep_admI (i : Fin (2 ^ hcL l h)) {U : IW P h Lr Lc Li Scc → Prop}
    (hro : ∀ r, ¬U (roPl P h Lr Lc Li Scc r)) (hwa : ¬U (waW P h Lr Lc Li Scc))
    (hpc : ∀ x, ¬U (pcW P h Lr Lc Li Scc x)) (hch : ∀ s, ¬U (chW P h Lr Lc Li Scc s))
    (hres : ∀ b d k, ¬U ((ulay P h Lr Lc Li Scc).W.yW (RRev.trG (hHn h) i b) d k)) :
    Parity.Indep U (fun z => AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
      (z ∘ chPl P h Lr Lc Li Scc i)) := by
  intro z z' hzz
  refine admG_eq_of_agree RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h))
    (fun v => hzz _ (hpc _)) (fun v => hzz _ (hpc _)) (fun v => hzz _ (hpc _))
    (fun m => hzz _ (hpc _)) (fun s => hzz _ (hch _)) (fun d b k => hzz _ (hres b d k)) ?_
  intro x
  rcases chPl_rmV P h Lr Lc Li Scc i x with ⟨r, hr⟩ | hw
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = z' (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _))
    rw [hr]
    exact hzz _ (hro r)
  · show z (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _)) = z' (chPl P h Lr Lc Li Scc i (rmI P h Lr Lc Li Scc _))
    rw [hw]
    exact hzz _ hwa

end AdmI

section WireFacts

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- A destination wire of the supply. -/
def yI (c : Fin (Hn l h)) (d : Fin 3) (β : Fin (P.wid h + P.wid h)) : IW P h Lr Lc Li Scc :=
  sup P h Lr Lc Li Scc (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (c, d, β)))))))))

lemma yW_eq_yI (c : Fin (Hn l h)) (d : Fin 3) (β : Fin (P.wid h + P.wid h)) :
    (ulay P h Lr Lc Li Scc).W.yW c d β = yI P h Lr Lc Li Scc c d β := rfl

lemma yI_inj {c c' : Fin (Hn l h)} {d d' : Fin 3} {β β' : Fin (P.wid h + P.wid h)}
    (e : yI P h Lr Lc Li Scc c d β = yI P h Lr Lc Li Scc c' d' β') : c = c' ∧ d = d' ∧ β = β' := by
  simp only [yI, sup, sN, CallW.sc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
  exact e

lemma yI_ne_per (c d β) (y : CXh l (h + 1)) : yI P h Lr Lc Li Scc c d β ≠ CallW.per y := by
  simp [yI, sup, sN, CallW.sc, CallW.per]

lemma roPl_ne_per (r : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (y : CXh l (h + 1)) :
    roPl P h Lr Lc Li Scc r ≠ CallW.per y := by
  rcases roPl_cases P h Lr Lc Li Scc r with ⟨x, hx⟩ | ⟨b, hb⟩ | ⟨p, hp⟩ | ⟨ck, hk⟩ | ⟨k, hk⟩ | hx
  · rw [hx]; simp [CallW.ro, CallW.per]
  · rw [hb]; simp [CallW.li, CallW.per]
  · rw [hp]; simp [gW', sN, CallW.sc, CallW.per]
  · rw [hk]; simp [cwd, sN, CallW.sc, CallW.per]
  · rw [hk]; simp [ctw, sN, CallW.sc, CallW.per]
  · rw [hx]; simp [cax, sN, CallW.sc, CallW.per]

lemma roPl_ne_yI (r : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (c d β) :
    roPl P h Lr Lc Li Scc r ≠ yI P h Lr Lc Li Scc c d β := by
  rcases roPl_cases P h Lr Lc Li Scc r with ⟨x, hx⟩ | ⟨b, hb⟩ | ⟨p, hp⟩ | ⟨ck, hk⟩ | ⟨k, hk⟩ | hx
  · rw [hx]; simp [CallW.ro, yI, sup, sN, CallW.sc]
  · rw [hb]; simp [CallW.li, yI, sup, sN, CallW.sc]
  · rw [hp]; simp [gW', yI, sup, sN, CallW.sc]
  · rw [hk]; simp [cwd, yI, sup, sN, CallW.sc]
  · rw [hk]; simp [ctw, yI, sup, sN, CallW.sc]
  · rw [hx]; simp [cax, yI, sup, sN, CallW.sc]

lemma chLab_ne_per (k : Fin (Lr + Lc + Lch P h Li)) (y : CXh l (h + 1)) :
    chLab P h Lr Lc Li Scc k ≠ CallW.per y := by
  rcases chLab_cases P h Lr Lc Li Scc k with ⟨x, hx⟩ | ⟨b, hb⟩ | hx
  · rw [hx]; simp [CallW.ro, CallW.per]
  · rw [hb]; simp [CallW.li, CallW.per]
  · rw [hx]; simp [waW, CallW.md, CallW.per]

lemma chLab_ne_yI (k : Fin (Lr + Lc + Lch P h Li)) (c d β) :
    chLab P h Lr Lc Li Scc k ≠ yI P h Lr Lc Li Scc c d β := by
  rcases chLab_cases P h Lr Lc Li Scc k with ⟨x, hx⟩ | ⟨b, hb⟩ | hx
  · rw [hx]; simp [CallW.ro, yI, sup, sN, CallW.sc]
  · rw [hb]; simp [CallW.li, yI, sup, sN, CallW.sc]
  · rw [hx]; simp [waW, CallW.md, yI, sup, sN, CallW.sc]

lemma waW_ne_yI (c d β) : waW P h Lr Lc Li Scc ≠ yI P h Lr Lc Li Scc c d β := by
  simp [waW, CallW.md, yI, sup, sN, CallW.sc]

lemma enW_ne_yI (c d β) : enW P h Lr Lc Li Scc ≠ yI P h Lr Lc Li Scc c d β := by
  simp [enW, yI, sup, sN, CallW.sc]

lemma pcW_ne_yI (x : PieceR l h) (c d β) : pcW P h Lr Lc Li Scc x ≠ yI P h Lr Lc Li Scc c d β := by
  simp [pcW, yI, sup, sN, CallW.sc]

lemma chW_ne_yI (x : Scc) (c d β) : chW P h Lr Lc Li Scc x ≠ yI P h Lr Lc Li Scc c d β := by
  simp [chW, yI, sup, sN, CallW.sc]

lemma tsW_ne_yI (x : TsA l h) (c d β) : tsW P h Lr Lc Li Scc x ≠ yI P h Lr Lc Li Scc c d β := by
  simp [tsW, yI, sup, sN, CallW.sc]

lemma q4W_ne_yI (x : NW4 (hcL l h) (jcL l h) (CWt l h) (CDt l h)) (c d β) :
    q4W P h Lr Lc Li Scc x ≠ yI P h Lr Lc Li Scc c d β := by
  simp [q4W, yI, sup, sN, CallW.sc, CallW.per]

end WireFacts

section CoreRec

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The timestamped product of an invocation**: its time slots in order, each with the
timestamp transpositions around its colour circuit. -/
noncomputable def coreI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h))) :
    Circ (IW P h Lr Lc Li Scc) :=
  chainX (fun i => tsMember (qI P h Lr Lc Li Scc) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc)
    (tsW P h Lr Lc Li Scc) (colF l h i) (colF l h i.rev)
    (slotC P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i))) (List.finRange (2 ^ hcL l h))

/-- **The rows of the core**: every slot's calls admissible, clean transposition ancillas. -/
def CoreOK (z : Bits (IW P h Lr Lc Li Scc)) : Prop :=
  (∀ i, AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z ∘ chPl P h Lr Lc Li Scc i)) ∧
    ∀ m, z (tsW P h Lr Lc Li Scc m) = false

lemma ndI_congr (desc : P.DescF (F := F) (h + 1) Lr Lc Li) {z z' : Bits (IW P h Lr Lc Li Scc)}
    (hro : ∀ r, z (CallW.ro r) = z' (CallW.ro r)) (hli : ∀ b, z (CallW.li b) = z' (CallW.li b)) :
    ndI P h Lr Lc Li Scc desc z = ndI P h Lr Lc Li Scc desc z' := by
  have e1 : z ∘ CallW.ro = z' ∘ CallW.ro := funext hro
  have e2 : z ∘ CallW.li = z' ∘ CallW.li := funext hli
  unfold ndI
  rw [show z ∘ CallW.ro ∘ RoC.yr = (z ∘ CallW.ro) ∘ RoC.yr from rfl,
    show z ∘ CallW.ro ∘ RoC.yc = (z ∘ CallW.ro) ∘ RoC.yc from rfl,
    show z ∘ CallW.ro ∘ RoC.yi = (z ∘ CallW.ro) ∘ RoC.yi from rfl, e1, e2]
  rfl

/-- The piece of a slot reads the label, the inner label and the selector only. -/
lemma BI_congr (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h))
    {z z' : Bits (IW P h Lr Lc Li Scc)} (hro : ∀ r, z (CallW.ro r) = z' (CallW.ro r))
    (hli : ∀ b, z (CallW.li b) = z' (CallW.li b))
    (hsel : ∀ s, z (q4W P h Lr Lc Li Scc (.inl s)) = z' (q4W P h Lr Lc Li Scc (.inl s))) :
    BI P hl h Lr Lc Li Scc desc i z = BI P hl h Lr Lc Li Scc desc i z' := by
  have e1 : UI P hl h Lr Lc Li Scc desc z = UI P hl h Lr Lc Li Scc desc z' := by
    unfold UI
    rw [ndI_congr P h Lr Lc Li Scc desc hro hli]
  have e2 : z ∘ selW (nlI P h Lr Lc Li Scc).q4 = z' ∘ selW (nlI P h Lr Lc Li Scc).q4 :=
    funext fun s => hsel s
  funext a
  unfold BI
  rw [e1, e2]

lemma readsOff_BI (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (i : Fin (2 ^ hcL l h)) :
    ReadsOff (qI P h Lr Lc Li Scc) (BI P hl h Lr Lc Li Scc desc i) := by
  intro z v
  apply BI_congr
  · intro r
    exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => qI_ne P h Lr Lc Li Scc
      (fun y => by simp [CallW.ro, CallW.per]) x hx)
  · intro b
    exact Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => qI_ne P h Lr Lc Li Scc
      (fun y => by simp [CallW.li, CallW.per]) x hx)
  · intro s
    refine Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ => ?_)
    have := q4W_injective P h Lr Lc Li Scc hx
    simp at this

end CoreRec

section CoreRec2

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

lemma mem_slI {i : Fin (2 ^ hcL l h)} {cd : Fin (Hn l h) × Fin 3} (hcd : cd ∈ slI h i) :
    ∃ b d, cd = (RRev.trG (hHn h) i b, d) := by
  unfold slI at hcd
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcd
  obtain ⟨d, b, rfl⟩ := hcd
  exact ⟨b, d, rfl⟩

/-- A prepared pending state changes only its destination pair. -/
lemma pres_pendS (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (cd : Fin (Hn l h) × Fin 3) :
    Supply.Pres (pendS P hl h Lr Lc Li Scc desc cd)
      (fun v => ∃ β, yI P h Lr Lc Li Scc cd.1 cd.2 β = v) := by
  show Supply.Pres (pendOf (chLab P h Lr Lc Li Scc) ((ulay P h Lr Lc Li Scc).W.yW cd.1 cd.2) _) _
  unfold pendOf selQ
  exact pres_mul' (pres_mono_id _ _) (pres_of_frame (Parity.frame_hReg _))

/-- A register-local operator on the node's wires commutes with a prepared pending state when it
does not read the destination pairs. -/
lemma commute_qI_pendS (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (cd : Fin (Hn l h) × Fin 3)
    {A : Bits (IW P h Lr Lc Li Scc) → Op (NW (hcL l h) (jcL l h) (CWt l h) (CDt l h))}
    (hAq : ReadsOff (qI P h Lr Lc Li Scc) A)
    (hAy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) A) :
    Commute (blk (qI P h Lr Lc Li Scc) A) (pendS P hl h Lr Lc Li Scc desc cd) := by
  show Commute _ (pendOf (chLab P h Lr Lc Li Scc) ((ulay P h Lr Lc Li Scc).W.yW cd.1 cd.2) _)
  refine commute_blk_pendOf (qI_injective P h Lr Lc Li Scc) hAq _ _ _
    (fun k a e => chLab_ne_per P h Lr Lc Li Scc k _ e)
    (fun k a e => yI_ne_per P h Lr Lc Li Scc _ _ _ _ e) ?_
  exact hAy.mono fun v ⟨β, hβ⟩ => ⟨cd.1, cd.2, β, hβ⟩

/-- A register-local operator on the node's wires commutes with a product of prepared pending
states. -/
lemma commute_qI_prod (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (L : List (Fin (Hn l h) × Fin 3))
    {A : Bits (IW P h Lr Lc Li Scc) → Op (NW (hcL l h) (jcL l h) (CWt l h) (CDt l h))}
    (hAq : ReadsOff (qI P h Lr Lc Li Scc) A)
    (hAy : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v) A) :
    Commute (blk (qI P h Lr Lc Li Scc) A) ((L.map (pendS P hl h Lr Lc Li Scc desc)).prod) :=
  Commute.list_prod_right _ _ fun X hX => by
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hX
    exact commute_qI_pendS P hl h Lr Lc Li Scc desc cd hAq hAy

lemma tprod_cast {α : Type*} [Monoid α] {n m : ℕ} (e : n = m) (f : Fin n → α) :
    tprod n f = tprod m (fun i => f (Fin.cast e.symm i)) := by
  subst e
  rfl

/-- **The steps of the time slots are the node's timestamped product.** -/
lemma tprod_stepF_I (desc : P.DescF (F := F) (h + 1) Lr Lc Li) (z : Bits (IW P h Lr Lc Li Scc)) :
    (tprod (2 ^ hcL l h) fun i => stepF (colF l h i) (colF l h i.rev)
        (BI P hl h Lr Lc Li Scc desc i) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc) z) =
      (nlI P h Lr Lc Li Scc).coreF (UI P hl h Lr Lc Li Scc desc) z := by
  have hlen := length_csL l h
  have e := tprod_stepF (csL l h) (UI P hl h Lr Lc Li Scc desc)
    (fun z => σOf (z ∘ selW (nlI P h Lr Lc Li Scc).q4)) (waW P h Lr Lc Li Scc)
    (enW P h Lr Lc Li Scc) z
  rw [tprod_cast hlen] at e
  show _ = execOp (tsProd (tsListG4 (csL l h) (UI P hl h Lr Lc Li Scc desc z)
    (σOf (z ∘ selW (nlI P h Lr Lc Li Scc).q4)))) (z (waW P h Lr Lc Li Scc)) (z (enW P h Lr Lc Li Scc))
  rw [← e]
  refine congrArg _ (funext fun i => ?_)
  have h1 : (csL l h).get (Fin.cast hlen.symm i) = colF l h i := rfl
  have h2 : (csL l h).get (Fin.cast hlen.symm i).rev = colF l h i.rev := by
    rw [← Fin.cast_rev]
    rfl
  rw [h1, h2]
  rfl

end CoreRec2

section CoreRec3

variable {l : ℕ} (P : Plan l) {F : SeedFamily l} (hl : 4095 ≤ l) (h Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc] [Rk Scc]

/-- **The records of the core of an invocation.** On every input whose rows admit every slot's
calls with clean transposition ancillas, the core takes the product of the prepared pending
states, in chronological order, to the node's timestamped product on the node's wires, with the
records of all calls of all slots. -/
theorem records_coreI (hh : h ≤ P.top) (desc : P.DescF (F := F) (h + 1) Lr Lc Li)
    (cs : Fin (2 ^ hcL l h) → Circ (P.CW h Lr Lc (Lch P h Li) Scc))
    (hcs : ∀ i, P.CallRec hl (childDesc P hl h Lr Lc Li desc i) (cs i) (teleWeights (P.A h)))
    {Kc : Type} [Fintype Kc] [DecidableEq Kc] (E : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ)
    (hE : ∀ z k, E z k ≠ 0 → CoreOK P h Lr Lc Li Scc z) :
    RecordsAre (coreI P hl h Lr Lc Li Scc hh desc cs hcs)
      (((lI (l := l) h).map (pendS P hl h Lr Lc Li Scc desc)).prod * E)
      (blk (qI P h Lr Lc Li Scc) ((nlI P h Lr Lc Li Scc).coreF (UI P hl h Lr Lc Li Scc desc)) * E) 1
      (teleWeights (3 * P.A h * 2 ^ hcL l h)) := by
  have hq := qI_injective P h Lr Lc Li Scc
  have hwa : ∀ x, qI P h Lr Lc Li Scc x ≠ waW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [waW, CallW.md, CallW.per])
  have hwe : ∀ x, qI P h Lr Lc Li Scc x ≠ enW P h Lr Lc Li Scc :=
    qI_ne P h Lr Lc Li Scc (fun y => by simp [enW, sN, CallW.sc, CallW.per])
  have hqa : ∀ i x, tsW P h Lr Lc Li Scc i ≠ qI P h Lr Lc Li Scc x := fun i x e =>
    qI_ne P h Lr Lc Li Scc (fun y => by simp [tsW, sN, CallW.sc, CallW.per]) x e.symm
  -- the wires read by the steps
  have hrwa := readsOff_wire (r := qI P h Lr Lc Li Scc) hwa
  have hrwe := readsOff_wire (r := qI P h Lr Lc Li Scc) hwe
  have hBq := readsOff_BI P hl h Lr Lc Li Scc desc
  have hBy : ∀ i, Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
      (BI P hl h Lr Lc Li Scc desc i) := by
    intro i z z' hzz
    apply BI_congr
    · intro r
      exact hzz _ fun ⟨c, d, β, e⟩ => by
        have := congrArg (fun x => x) e
        simp [yI, sup, sN, CallW.sc, CallW.ro] at this
    · intro b
      exact hzz _ fun ⟨c, d, β, e⟩ => by simp [yI, sup, sN, CallW.sc, CallW.li] at e
    · intro s'
      exact hzz _ fun ⟨c, d, β, e⟩ => q4W_ne_yI P h Lr Lc Li Scc _ c d β e.symm
  have hway : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
      (fun z : Bits (IW P h Lr Lc Li Scc) => z (waW P h Lr Lc Li Scc)) :=
    fun z z' hzz => hzz _ fun ⟨c, d, β, e⟩ => waW_ne_yI P h Lr Lc Li Scc c d β e.symm
  have hwey : Parity.Indep (fun v => ∃ c d β, yI P h Lr Lc Li Scc c d β = v)
      (fun z : Bits (IW P h Lr Lc Li Scc) => z (enW P h Lr Lc Li Scc)) :=
    fun z z' hzz => hzz _ fun ⟨c, d, β, e⟩ => enW_ne_yI P h Lr Lc Li Scc c d β e.symm
  -- the slots
  set S : Fin (2 ^ hcL l h) → Op (IW P h Lr Lc Li Scc) := fun i =>
    ((slI h i).map (pendS P hl h Lr Lc Li Scc desc)).prod with hS
  set U : Fin (2 ^ hcL l h) → IW P h Lr Lc Li Scc → Prop := fun i v =>
    ∃ b d β, yI P h Lr Lc Li Scc (RRev.trG (hHn h) i b) d β = v with hU
  have hSU : ∀ i, Supply.Pres (S i) (U i) := by
    intro i
    refine Level.pres_list_prod _ fun X hX => ?_
    obtain ⟨cd, hcd, rfl⟩ := List.mem_map.1 hX
    obtain ⟨b, d, rfl⟩ := mem_slI h hcd
    exact pres_mono' (pres_pendS P hl h Lr Lc Li Scc desc _) fun v ⟨β, hβ⟩ => ⟨b, d, β, hβ⟩
  have hAdm : ∀ i, Parity.Indep (fun v => ∃ x, qI P h Lr Lc Li Scc x = v)
      (fun z => AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z ∘ chPl P h Lr Lc Li Scc i)) :=
    fun i => indep_admI P h Lr Lc Li Scc i
      (fun r ⟨x, hx⟩ => roPl_ne_per P h Lr Lc Li Scc r _ hx.symm)
      (fun ⟨x, hx⟩ => hwa x hx)
      (fun x ⟨y, hy⟩ => qI_ne P h Lr Lc Li Scc (fun y' => by simp [pcW, sN, CallW.sc, CallW.per]) y hy)
      (fun x ⟨y, hy⟩ => qI_ne P h Lr Lc Li Scc (fun y' => by simp [chW, sN, CallW.sc, CallW.per]) y hy)
      (fun b d k ⟨y, hy⟩ => yI_ne_per P h Lr Lc Li Scc _ _ _ _ hy.symm)
  have hSA : ∀ i, Parity.Indep (fun v => ∃ i', i' ≠ i ∧ U i' v)
      (fun z => AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z ∘ chPl P h Lr Lc Li Scc i)) :=
    fun i => indep_admI P h Lr Lc Li Scc i
      (fun r ⟨i', _, b, d, β, e⟩ => roPl_ne_yI P h Lr Lc Li Scc r _ _ _ e.symm)
      (fun ⟨i', _, b, d, β, e⟩ => waW_ne_yI P h Lr Lc Li Scc _ _ _ e.symm)
      (fun x ⟨i', _, b, d, β, e⟩ => pcW_ne_yI P h Lr Lc Li Scc x _ _ _ e.symm)
      (fun x ⟨i', _, b, d, β, e⟩ => chW_ne_yI P h Lr Lc Li Scc x _ _ _ e.symm)
      (fun b d k ⟨i', hi', b', d', β, e⟩ => by
        have e' : yI P h Lr Lc Li Scc (RRev.trG (hHn h) i' b') d' β =
            yI P h Lr Lc Li Scc (RRev.trG (hHn h) i b) d k := e
        exact hi' (RRev.trG_inj (hHn h) (yI_inj P h Lr Lc Li Scc e').1).1)
  have hUa : ∀ i v k, U i v → v ≠ tsW P h Lr Lc Li Scc k := by
    rintro i v k ⟨b, d, β, rfl⟩ e
    exact tsW_ne_yI P h Lr Lc Li Scc k _ _ _ e.symm
  have hSanc : ∀ i (X : Matrix (Bits (IW P h Lr Lc Li Scc)) Kc ℂ),
      (∀ z k, X z k ≠ 0 → ∀ m, z (tsW P h Lr Lc Li Scc m) = false) →
      ∀ z k, (S i * X) z k ≠ 0 → ∀ m, z (tsW P h Lr Lc Li Scc m) = false := by
    intro i X hX
    refine supp_mul_of_pres (hSU i) ?_ hX
    intro z z' hzz
    have e : ∀ m, z (tsW P h Lr Lc Li Scc m) = z' (tsW P h Lr Lc Li Scc m) := fun m =>
      hzz _ (fun hu => hUa i _ m hu rfl)
    simp only [e]
  have hcomS : ∀ i, Commute (S i) (blk (qI P h Lr Lc Li Scc) (fun z => tsOp (colF l h i)
      (colF l h i.rev) (fun a e => e && a) (z (waW P h Lr Lc Li Scc)) (z (enW P h Lr Lc Li Scc)))) := by
    intro i
    refine (commute_qI_prod P hl h Lr Lc Li Scc desc _ ?_ ?_).symm
    · intro z v
      have e1 : Function.extend (qI P h Lr Lc Li Scc) v z (waW P h Lr Lc Li Scc) =
          z (waW P h Lr Lc Li Scc) := hrwa z v
      have e2 : Function.extend (qI P h Lr Lc Li Scc) v z (enW P h Lr Lc Li Scc) =
          z (enW P h Lr Lc Li Scc) := hrwe z v
      show tsOp _ _ _ _ _ = tsOp _ _ _ _ _
      rw [e1, e2]
    · intro z z' hzz
      have e1 : z (waW P h Lr Lc Li Scc) = z' (waW P h Lr Lc Li Scc) := hway z z' hzz
      have e2 : z (enW P h Lr Lc Li Scc) = z' (enW P h Lr Lc Li Scc) := hwey z z' hzz
      show tsOp _ _ _ _ _ = tsOp _ _ _ _ _
      rw [e1, e2]
  have hOS : ∀ i i', i ≠ i' → Commute (blk (qI P h Lr Lc Li Scc) (stepF (colF l h i) (colF l h i.rev)
      (BI P hl h Lr Lc Li Scc desc i) (waW P h Lr Lc Li Scc) (enW P h Lr Lc Li Scc))) (S i') := by
    intro i i' _
    refine commute_qI_prod P hl h Lr Lc Li Scc desc _ ?_ ?_
    · intro z v
      have e1 : Function.extend (qI P h Lr Lc Li Scc) v z (waW P h Lr Lc Li Scc) = z (waW P h Lr Lc Li Scc) :=
        hrwa z v
      have e2 : Function.extend (qI P h Lr Lc Li Scc) v z (enW P h Lr Lc Li Scc) = z (enW P h Lr Lc Li Scc) :=
        hrwe z v
      unfold stepF
      rw [e1, e2, hBq i z v]
    · intro z z' hzz
      have e1 : z (waW P h Lr Lc Li Scc) = z' (waW P h Lr Lc Li Scc) := hway z z' hzz
      have e2 : z (enW P h Lr Lc Li Scc) = z' (enW P h Lr Lc Li Scc) := hwey z z' hzz
      have e3 := hBy i z z' hzz
      unfold stepF
      rw [e1, e2, e3]
  have hr := records_tsChain hq hwa hwe (disjI P h Lr Lc Li Scc) hqa
    (fun i => colF l h i) (fun i => colF l h i.rev) (fun i => BI P hl h Lr Lc Li Scc desc i) hBq
    (fun i => slotC P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i)) S
    (fun i z => AdmG RoC.Good (roV Lr Lc (Li + P.Lin (h + 1)) (P.kr h)) (z ∘ chPl P h Lr Lc Li Scc i))
    U (3 * P.A h)
    (fun i X hX => records_slotI P hl h Lr Lc Li Scc hh desc i (cs i) (hcs i) X hX)
    hAdm hSU hSA hUa hSanc hcomS hOS E (fun z k hz => hE z k hz)
  have hin : ((lI (l := l) h).map (pendS P hl h Lr Lc Li Scc desc)).prod =
      ((List.finRange (2 ^ hcL l h)).map S).prod := by
    rw [lI_eq_flatMap, List.map_flatMap, prod_flatMap']
  rw [hin]
  simp only [tprod_stepF_I P hl h Lr Lc Li Scc desc] at hr
  exact hr

end CoreRec3

end Level

end Graded
