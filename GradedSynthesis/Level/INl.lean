import GradedSynthesis.Level.ISlot

/-!
# The node wrapper of an invocation

The node wrapper (`NodeLay`) of an invocation at height `h + 1`: the node's wires are the
persistent wires read through `eN4`, the direction is the invocation's direction wire, the
enable is the enable wire of the scratch, and the ancillas of the sign and flag step and of the
grade steps are scratch wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Level

open Prog Round Depth Supply Bank

variable {l : ℕ} (P : Plan l) (h Lr Lc Li : ℕ) (Scc : Type) [Fintype Scc] [DecidableEq Scc]

/-- **The node wrapper of an invocation.** -/
noncomputable def nlI : NodeLay (hcL l h) (jcL l h) (CWt l h) (CDt l h) (IW P h Lr Lc Li Scc) where
  q4 := q4W P h Lr Lc Li Scc
  wa := waW P h Lr Lc Li Scc
  we := enW P h Lr Lc Li Scc
  anS := anSW P h Lr Lc Li Scc
  anG := anGW P h Lr Lc Li Scc

lemma q4W_injective : Function.Injective (q4W P h Lr Lc Li Scc) := by
  intro x y hxy
  simp only [q4W, CallW.per, Sum.inr.injEq, Sum.inl.injEq] at hxy
  exact (eN4 h).injective hxy

/-- The wires of the node wrapper of an invocation are distinct. -/
theorem nlI_OK : (nlI P h Lr Lc Li Scc).OK where
  q4_inj := q4W_injective P h Lr Lc Li Scc
  wa_we := by simp [nlI, waW, enW, sN, CallW.md, CallW.sc]
  q4_wa := fun x => by simp [nlI, q4W, waW, CallW.per, CallW.md]
  q4_we := fun x => by simp [nlI, q4W, enW, sN, CallW.per, CallW.sc]
  anS_inj := fun a b hab => by simpa [nlI, anSW, sN, CallW.sc] using hab
  anG_inj := fun a b hab => by simpa [nlI, anGW, sN, CallW.sc] using hab
  anS_q4 := fun k x => by simp [nlI, q4W, anSW, sN, CallW.per, CallW.sc]
  anG_q4 := fun k x => by simp [nlI, q4W, anGW, sN, CallW.per, CallW.sc]
  anS_wa := fun k => by simp [nlI, waW, anSW, sN, CallW.md, CallW.sc]
  anS_we := fun k => by simp [nlI, enW, anSW, sN, CallW.sc]
  anG_wa := fun k => by simp [nlI, waW, anGW, sN, CallW.md, CallW.sc]
  anG_we := fun k => by simp [nlI, enW, anGW, sN, CallW.sc]

end Level

end Graded
