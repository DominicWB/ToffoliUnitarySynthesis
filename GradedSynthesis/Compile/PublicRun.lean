import GradedSynthesis.Compile.LazyOneRun
import GradedSynthesis.Compile.RunG
import GradedSynthesis.Tower.Public

/-!
# The circuit of a lazy run with routers attached to the public layout

**`lazy_public_circuit`**: for every returned outcome of the lazy run (`LzOut`, which holds on
every outcome of positive weight, `one_run_lazy`) and for **any** routing graphs that pass the
checker on the public layout of the run's tower (`(runD N).layout`, `Tower/Public.lean`), the
tower description with these graphs attached is the rerouted tower, and the compiler's circuit
for it implements `Vrun` for the words of the final caches and the accepted samples, with the
non-Clifford count, width (the number of wires: data, ancillas and temporaries) and emitted
description of size at most `CrunTG ε₀ · N`, `CrunTG ε₀ · N` and `CrunDG ε₀ · N⁴`, and
full-output error `ε₀`. All three bounds are conjuncts of the statement. Neither a table of words nor the
routing graphs stored in `runD` is used.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.Compile

open Prog Root Count Sec4 Sec4.Sched Sec5 Exact Exec Exec.RT Layout Tower

local notation "𝕊" N:max => Sq (Fintype.card (Fin (qRun N)))

/-- **The circuit of a returned lazy run, for any graphs that pass the checker on the public
layout.** -/
theorem lazy_public_circuit {ε₀ : ℝ} (hε0 : 0 < ε₀) (hε : ε₀ ≤ 1 / 2) {N : ℕ} (hN : 2 ≤ N)
    {eM wM : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : ∃ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U₀‖ ≤ rhoD ε₀) (τ : ℕ → ℝ)
    (l : List (LRec (𝕊 N))) (hl : LzOut ε₀ M τ eM wM l true)
    (gs : (runD N).layout.Graphs) (hgs : (runD N).layout.Passes gs) :
    (runD N).layout.attach gs hgs = (runD N).reroute ((runD N).choiceOf gs hgs) ∧
    Implements (runCircG ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs))
      (cleanEmb _ _) (Vrun (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) ε₀) ∧
    ((runCircG ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs)).tcount : ℝ) ≤
      CrunTG ε₀ * N ∧
    (Fintype.card ((Fin (qRun N) ⊕ Anc (PofG kStart ε₀)
      (concWork (Fintype.card (Fin (qRun N))))) ⊕
      Tmp (PofG kStart ε₀) (LofG kStart ε₀)
        (runTG ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs))
        (concWork (Fintype.card (Fin (qRun N))))) : ℝ) ≤ CrunTG ε₀ * N ∧
    (emitRun ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs)).circ =
      runCircG ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs) ∧
    ((emitRun ε₀ M τ (θL (σC (hSrun N) τ) l) (ωL l) ((runD N).choiceOf gs hgs)).size : ℝ) ≤
      CrunDG ε₀ * N ^ 4 ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ rhoD ε₀ →
      DiamondLE (Vrun (hSrun N) τ (θL (σC (hSrun N) τ) l) (ωL l) (X0 ε₀ (qRun N) M) ε₀ *
          dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))))
        (dataEmb N (qRun N) (Anc (PofG kStart ε₀) (concWork (Fintype.card (Fin (qRun N))))) *
          U) ε₀ := by
  obtain ⟨hθ, hroot, -⟩ := hl.2 rfl
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := compile_runG hε0 hε hN M hM τ (θL (σC (hSrun N) τ) l) hθ
    (ωL l) hroot ((runD N).choiceOf gs hgs)
  exact ⟨TD.attach_eq_reroute _ gs hgs, h1, h2, h3, h4, h5, h6⟩

end Graded.Compile
