import GradedSynthesis

/-! # Axiom checks for the synthesis and compiler theorems -/

open Lean Elab Command

/-- `#assert_axioms a [x, …]`: the axioms of `a` are exactly `x, …` (fails otherwise). -/
elab "#assert_axioms " a:ident " [" xs:ident,* "]" : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let axs ← collectAxioms na
  let want ← xs.getElems.mapM fun x => liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
  let extra := axs.filter (fun x => !want.contains x)
  let missing := want.filter (fun x => !axs.contains x)
  if extra.isEmpty && missing.isEmpty then
    logInfo m!"{na}: axioms are exactly {want.toList}"
  else
    throwError m!"axiom check FAILED for {na}: extra {extra.toList}, missing {missing.toList}"

/-- `#project_axioms`: every axiom declared in a module of this project. -/
elab "#project_axioms" : command => do
  let env ← getEnv
  let found : Array Name := env.constants.fold (init := #[]) fun acc n ci =>
    match ci, env.getModuleIdxFor? n with
    | .axiomInfo _, some idx =>
      if (`GradedSynthesis).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n
      else acc
    | _, _ => acc
  let found := found.qsort (fun a b => a.toString < b.toString)
  logInfo m!"axioms declared in project modules ({found.size}): {found.toList}"

#project_axioms

#assert_axioms Graded.Count.graded_uniform [propext, Classical.choice, Quot.sound,
  Graded.tropp_hoeffding, Graded.meckes_concentration, Graded.bhh_design,
  Graded.bmprv_universal]

#assert_axioms Graded.Count.graded_uniform_half [propext, Classical.choice, Quot.sound,
  Graded.tropp_hoeffding, Graded.meckes_concentration, Graded.bhh_design, Graded.bmprv_universal]

#assert_axioms Graded.Count.graded_uniform_cliffordT [propext, Classical.choice, Quot.sound,
  Graded.tropp_hoeffding, Graded.meckes_concentration, Graded.bhh_design,
  Graded.bmprv_universal]

#assert_axioms Graded.Compile.compiler_theorem [propext, Classical.choice, Quot.sound,
  Graded.tropp_hoeffding, Graded.meckes_concentration, Graded.bhh_design,
  Graded.bmprv_universal]

#assert_axioms Graded.Compile.las_vegas_lazy [propext, Classical.choice, Quot.sound,
  Graded.tropp_hoeffding, Graded.meckes_concentration, Graded.bhh_design,
  Graded.bmprv_universal]
