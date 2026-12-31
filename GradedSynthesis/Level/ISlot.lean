import GradedSynthesis.Level.ISup

/-!
# The time slots of an invocation

Time slot `i` of an invocation at height `h + 1` runs the colour circuit of `Level/PShift.lean`
(`colourSG`) with the child call of the slot: colour `colF i` forward and `colF i.rev` in the
adjoint, the direction being the invocation's direction wire itself.

* `RoV`: the read-only region of the colour circuit: the child label without the direction, the
  child indicators and the child read scratch; `roV` embeds the child call's read-only region into
  `RoV ⊕ Fin 2`, the direction going to the colour's direction wire.
* `chPl i`: the placement of the colour circuit of slot `i` on the invocation's wires: label and
  indicators on the read-only region, the inner label, the direction and the indicators of the
  full label; the selector and the node's wires on the node's wires; the modes on the direction
  and the enable; the child scratch, child modes and computed bits on the shared registers; the
  resources of call `d`, bundle `b` on the supply's destination pair `(trG i b, d)`.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

/-- **The read-only region of a colour circuit**: the child label without the direction (`Lm`
internal bits), the child indicators (`Lg` internal bits) and the child read scratch. -/
abbrev RoV (Lr Lc Lm Lg Kr : ℕ) : Type :=
  (Fin Lr ⊕ (Fin Lc ⊕ Fin Lm)) ⊕
    ((Bits (Fin Lr) ⊕ (Bits (Fin Lc) ⊕ (Bits (Fin Lr) × Bits (Fin Lg)))) ⊕
      ((Bits (Fin Lc) × Fin Kr) ⊕ (Fin Kr ⊕ Unit)))

/-- **The child call's read-only region in the colour circuit**: all of it in `RoV` except the
direction, which is the colour's direction wire. -/
def roVf (Lr Lc Lm Kr : ℕ) : RoC Lr Lc (Lm + 1) Kr → RoV Lr Lc Lm (Lm + 1) Kr ⊕ Fin 2
  | .inl (.inl k) => .inl (.inl (.inl k))
  | .inl (.inr (.inl k)) => .inl (.inl (.inr (.inl k)))
  | .inl (.inr (.inr k)) => Fin.addCases (fun k' => .inl (.inl (.inr (.inr k')))) (fun _ => .inr 0) k
  | .inr x => .inl (.inr x)

/-- A left inverse of `roVf`. -/
def roVb (Lr Lc Lm Kr : ℕ) : RoV Lr Lc Lm (Lm + 1) Kr ⊕ Fin 2 → RoC Lr Lc (Lm + 1) Kr
  | .inl (.inl (.inl k)) => .inl (.inl k)
  | .inl (.inl (.inr (.inl k))) => .inl (.inr (.inl k))
  | .inl (.inl (.inr (.inr k))) => .inl (.inr (.inr (Fin.castSucc k)))
  | .inl (.inr x) => .inr x
  | .inr _ => .inl (.inr (.inr (Fin.last Lm)))

lemma roVb_roVf (Lr Lc Lm Kr : ℕ) : Function.LeftInverse (roVb Lr Lc Lm Kr) (roVf Lr Lc Lm Kr) := by
  rintro ((k | k | k) | x)
  · rfl
  · rfl
  · induction k using Fin.addCases with
    | left k => simp [roVf, roVb, Fin.addCases_left]; rfl
    | right k =>
      simp only [roVf, Fin.addCases_right, roVb]
      congr
      exact Fin.ext (by simp [Fin.val_last, Subsingleton.elim k 0])
  · rfl

lemma roVf_injective (Lr Lc Lm Kr : ℕ) : Function.Injective (roVf Lr Lc Lm Kr) :=
  (roVb_roVf Lr Lc Lm Kr).injective

/-- The embedding of the child call's read-only region. -/
def roV (Lr Lc Lm Kr : ℕ) : RoC Lr Lc (Lm + 1) Kr ↪ RoV Lr Lc Lm (Lm + 1) Kr ⊕ Fin 2 :=
  ⟨roVf Lr Lc Lm Kr, roVf_injective Lr Lc Lm Kr⟩

/-- The direction bit of the child label. -/
def kcD (Lr Lc Lm Kr : ℕ) : RoC Lr Lc (Lm + 1) Kr := RoC.yi (Fin.last Lm)

lemma roV_kcD (Lr Lc Lm Kr : ℕ) : roV Lr Lc Lm Kr (kcD Lr Lc Lm Kr) = .inr 0 := by
  show roVf Lr Lc Lm Kr (.inl (.inr (.inr (Fin.last Lm)))) = _
  have : (Fin.last Lm : Fin (Lm + 1)) = Fin.natAdd Lm 0 := Fin.ext (by simp)
  simp only [roVf, this, Fin.addCases_right]

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section SlotPl

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

/-- The wires of the colour circuit of a time slot. -/
abbrev CWs : Type :=
  CWg (RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) (hcL l h) (jcL l h) (CWt l h) (CDt l h)
    Scc (nbOf h) (P.wid h) 23 (2 * hcL l h) (nWg (hcL l h) (jcL l h) (CWt l h))

/-- The invocation's internal and inner label bits (the child label without the direction). -/
def yiM (k : Fin (Li + P.Lin (h + 1))) : IW P h Lr Lc Li Scc :=
  Fin.addCases (fun a => CallW.ro (RoC.yi a)) (fun b => CallW.li b) k

lemma yiM_cases (k : Fin (Li + P.Lin (h + 1))) :
    (∃ a, yiM P h Lr Lc Li Scc k = CallW.ro (RoC.yi a) ∧ k = Fin.castAdd _ a) ∨
      ∃ b, yiM P h Lr Lc Li Scc k = CallW.li b ∧ k = Fin.natAdd _ b := by
  induction k using Fin.addCases with
  | left a => exact Or.inl ⟨a, by simp [yiM, Fin.addCases_left], rfl⟩
  | right b => exact Or.inr ⟨b, by simp [yiM, Fin.addCases_right], rfl⟩

lemma yiM_injective : Function.Injective (yiM P h Lr Lc Li Scc) := by
  intro k k' hk
  rcases yiM_cases P h Lr Lc Li Scc k with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · rcases yiM_cases P h Lr Lc Li Scc k' with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · rw [ha, ha'] at hk; simp [CallW.ro, RoC.yi] at hk; rw [hk]
    · rw [ha, hb'] at hk; simp [CallW.ro, CallW.li] at hk
  · rcases yiM_cases P h Lr Lc Li Scc k' with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
    · rw [hb, ha'] at hk; simp [CallW.ro, CallW.li] at hk
    · rw [hb, hb'] at hk; simp [CallW.li] at hk; rw [hk]

/-- **The read-only region of the colour circuit on the invocation's wires.** -/
def roPl : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h) → IW P h Lr Lc Li Scc
  | .inl (.inl k) => CallW.ro (RoC.yr k)
  | .inl (.inr (.inl k)) => CallW.ro (RoC.yc k)
  | .inl (.inr (.inr k)) => yiM P h Lr Lc Li Scc k
  | .inr (.inl (.inl a)) => CallW.ro (RoC.iR a)
  | .inr (.inl (.inr (.inl c))) => CallW.ro (RoC.iC c)
  | .inr (.inl (.inr (.inr p))) => gW' P h Lr Lc Li Scc p
  | .inr (.inr (.inl ck)) => cwd P h Lr Lc Li Scc ck
  | .inr (.inr (.inr (.inl k))) => ctw P h Lr Lc Li Scc k
  | .inr (.inr (.inr (.inr _))) => cax P h Lr Lc Li Scc

/-- **The placement of the colour circuit of time slot `i`** on the invocation's wires. -/
noncomputable def chPl (i : Fin (2 ^ hcL l h)) : CWs P h Lr Lc Li Scc → IW P h Lr Lc Li Scc
  | .inl (.inl (.inl r)) => roPl P h Lr Lc Li Scc r
  | .inl (.inl (.inr (.inl s))) => q4W P h Lr Lc Li Scc (.inl s)
  | .inl (.inl (.inr (.inr m))) => Fin.cases (waW P h Lr Lc Li Scc) (fun _ => enW P h Lr Lc Li Scc) m
  | .inl (.inr v) => q4W P h Lr Lc Li Scc (.inr (.inr (.inr v)))
  | .inr (.inl s) => chW P h Lr Lc Li Scc s
  | .inr (.inr (.inl m)) => pcW P h Lr Lc Li Scc (.inl m)
  | .inr (.inr (.inr (.inl dbk))) =>
      (ulay P h Lr Lc Li Scc).W.yW (RRev.trG (hHn h) i dbk.2.1) dbk.1 dbk.2.2
  | .inr (.inr (.inr (.inr (.inl v)))) => pcW P h Lr Lc Li Scc (.inr (.inl v))
  | .inr (.inr (.inr (.inr (.inr (.inl v))))) => pcW P h Lr Lc Li Scc (.inr (.inr (.inl v)))
  | .inr (.inr (.inr (.inr (.inr (.inr v))))) => pcW P h Lr Lc Li Scc (.inr (.inr (.inr v)))

end SlotPl

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section SlotInj

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

lemma roPl_injective : Function.Injective (roPl P h Lr Lc Li Scc) := by
  rintro ((k | k | k) | (a | c | p) | (ck | k | u)) ((k' | k' | k') | (a' | c' | p') | (ck' | k' | u'))
    hkk'
  all_goals first
    | rfl
    | (simp only [roPl, gW', cwd, ctw, cax, sN, CallW.ro, CallW.sc, RoC.yr, RoC.yc, RoC.iR, RoC.iC,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hkk'; first | (subst hkk'; rfl) | done)
    | (simp only [roPl] at hkk'
       exact congrArg (fun x => (Sum.inl (Sum.inr (Sum.inr x)) :
         RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h))) (yiM_injective P h Lr Lc Li Scc hkk'))
    | (simp only [roPl] at hkk'
       rcases yiM_cases P h Lr Lc Li Scc k with ⟨a, ha, -⟩ | ⟨b, hb, -⟩ <;>
         first | rw [ha] at hkk' | rw [hb] at hkk'
       all_goals simp [gW', cwd, ctw, cax, sN, CallW.ro, CallW.sc, CallW.li, RoC.yr, RoC.yc,
         RoC.yi, RoC.iR, RoC.iC] at hkk')
    | (simp only [roPl] at hkk'
       rcases yiM_cases P h Lr Lc Li Scc k' with ⟨a, ha, -⟩ | ⟨b, hb, -⟩ <;>
         first | rw [ha] at hkk' | rw [hb] at hkk'
       all_goals simp [gW', cwd, ctw, cax, sN, CallW.ro, CallW.sc, CallW.li, RoC.yr, RoC.yc,
         RoC.yi, RoC.iR, RoC.iC] at hkk')

end SlotInj

end Level

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

section SlotInj2

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

/-- The wires of the read-only placement: label and indicators of the read-only region, the
inner label, or the scratch registers of the full-label indicators and the child read scratch. -/
lemma roPl_cases (r : RoV Lr Lc (Li + P.Lin (h + 1)) (Lch P h Li) (P.kr h)) :
    (∃ x, roPl P h Lr Lc Li Scc r = CallW.ro x) ∨ (∃ b, roPl P h Lr Lc Li Scc r = CallW.li b) ∨
      (∃ p, roPl P h Lr Lc Li Scc r = gW' P h Lr Lc Li Scc p) ∨
      (∃ ck, roPl P h Lr Lc Li Scc r = cwd P h Lr Lc Li Scc ck) ∨
      (∃ k, roPl P h Lr Lc Li Scc r = ctw P h Lr Lc Li Scc k) ∨
      roPl P h Lr Lc Li Scc r = cax P h Lr Lc Li Scc := by
  rcases r with ((k | k | k) | (a | c | p) | (ck | k | u))
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · rcases yiM_cases P h Lr Lc Li Scc k with ⟨a, ha, -⟩ | ⟨b, hb, -⟩
    · exact Or.inl ⟨_, ha⟩
    · exact Or.inr (Or.inl ⟨_, hb⟩)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma yW_ulay (c : Fin (Hn l h)) (d : Fin 3) (β : Fin (P.wid h + P.wid h)) :
    (ulay P h Lr Lc Li Scc).W.yW c d β =
      sup P h Lr Lc Li Scc (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl (c, d, β))))))))) := rfl

/-- A default wire of the colour circuit. -/
def cwsDef : CWs P h Lr Lc Li Scc := .inl (.inl (.inr (.inl 0)))

/-- **A left inverse of the placement of time slot `i`.** -/
noncomputable def chBack (i : Fin (2 ^ hcL l h)) : IW P h Lr Lc Li Scc → CWs P h Lr Lc Li Scc
  | .inl (.inl (.inl (.inl k))) => .inl (.inl (.inl (.inl (.inl k))))
  | .inl (.inl (.inl (.inr (.inl k)))) => .inl (.inl (.inl (.inl (.inr (.inl k)))))
  | .inl (.inl (.inl (.inr (.inr a)))) => .inl (.inl (.inl (.inl (.inr (.inr (Fin.castAdd _ a))))))
  | .inl (.inl (.inr (.inl (.inl a)))) => .inl (.inl (.inl (.inr (.inl (.inl a)))))
  | .inl (.inl (.inr (.inl (.inr (.inl c))))) => .inl (.inl (.inl (.inr (.inl (.inr (.inl c))))))
  | .inl (.inr b) => .inl (.inl (.inl (.inl (.inr (.inr (Fin.natAdd _ b))))))
  | .inr (.inl m) => if m = 1 then .inl (.inl (.inr (.inr 0))) else cwsDef P h Lr Lc Li Scc
  | .inr (.inr (.inl x)) =>
      match (eN4 (m := gridExp l) (hc := hcL l) (jc := jcL l) (bexp := bexp l) h).symm x with
      | .inl s => .inl (.inl (.inr (.inl s)))
      | .inr (.inr (.inr v)) => .inl (.inr v)
      | _ => cwsDef P h Lr Lc Li Scc
  | .inr (.inr (.inr (.inr (.inl (_))))) => .inl (.inl (.inr (.inr 1)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (p))))))) => .inl (.inl (.inl (.inr (.inl (.inr (.inr p))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl (ck))))))))) => .inl (.inl (.inl (.inr (.inr (.inl ck)))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl (k)))))))))) => .inl (.inl (.inl (.inr (.inr (.inr (.inl k))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (_)))))))))) => .inl (.inl (.inl (.inr (.inr (.inr (.inr ()))))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl ((c, d, β)))))))))))))))))))) =>
      if RRev.colG (hHn h) c = i then .inr (.inr (.inr (.inl (d, RRev.eltG (hHn h) c, β))))
      else cwsDef P h Lr Lc Li Scc
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inl (m))))))))))))))) => .inr (.inr (.inl m))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inl (v)))))))))))))))) => .inr (.inr (.inr (.inr (.inl v))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inl (v))))))))))))))))) => .inr (.inr (.inr (.inr (.inr (.inl v)))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (v))))))))))))))))) => .inr (.inr (.inr (.inr (.inr (.inr v)))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s)))))))))))))) => .inr (.inl s)
  | _ => cwsDef P h Lr Lc Li Scc

lemma chBack_chPl (i : Fin (2 ^ hcL l h)) :
    Function.LeftInverse (chBack P h Lr Lc Li Scc i) (chPl P h Lr Lc Li Scc i) := by
  rintro (((((k | k | k) | (a | c | p) | (ck | k | u)) | (s | m)) | v) |
    (s | (m | (⟨d, b, k⟩ | (v | (v | v))))))
  · rfl
  · rfl
  · induction k using Fin.addCases with
    | left a => simp [chPl, roPl, yiM, Fin.addCases_left, chBack, CallW.ro, RoC.yi]
    | right b => simp [chPl, roPl, yiM, Fin.addCases_right, chBack, CallW.li]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases u; rfl
  · simp only [chPl, q4W, CallW.per, chBack, Equiv.symm_apply_apply]
  · rcases m with ⟨_ | _ | _, hm⟩
    · rfl
    · rfl
    · omega
  · simp only [chPl, q4W, CallW.per, chBack, Equiv.symm_apply_apply]
  · rfl
  · rfl
  · show chBack P h Lr Lc Li Scc i ((ulay P h Lr Lc Li Scc).W.yW (RRev.trG (hHn h) i b) d k) = _
    rw [yW_ulay]
    simp only [sup, sN, CallW.sc, chBack, RRev.colG_trG, RRev.eltG_trG, if_true]
  · rfl
  · rfl
  · rfl

/-- **The placement of a time slot is injective.** -/
lemma chPl_injective (i : Fin (2 ^ hcL l h)) : Function.Injective (chPl P h Lr Lc Li Scc i) :=
  (chBack_chPl P h Lr Lc Li Scc i).injective

end SlotInj2

end Level

end Graded
