import GradedSynthesis.Closures.BitMachine.Language.BitWhile

/-!
# Programs with a finite table

A program for the bit machine can contain the answers for finitely many inputs.

* `exists_literal`: every value is the value of an expression whose bit cost does not depend on the
  registers.
* `exists_prog_with_table`: given a program and finitely many inputs with prescribed outputs, one
  program writes the prescribed output on each of these inputs and does what the given program does
  on all others. The additional bit cost is linear in the length of the input.

This is used for Lemma 7.2, where only finitely many pairs `(M, h)` lie below the threshold of
Lemma 6.2.
-/

namespace Graded.Paper.PackingMachine

open Graded.BitWhile

mutual

/-- Every value is the value of an expression with a fixed bit cost. -/
theorem exists_literal : ∀ v : Val, ∃ (e : Expr) (c : ℕ), ∀ env, evalExpr env e = (v, c)
  | .int z => ⟨.const z, z.natAbs.size + 2, fun _ => rfl⟩
  | .arr xs => by
    obtain ⟨e, c, he⟩ := exists_literal_append xs [] .emptyArr 1 fun _ => rfl
    exact ⟨e, c, by simpa using he⟩

/-- Appending fixed values to an array that is the value of an expression with a fixed cost. -/
theorem exists_literal_append : ∀ (xs ys : List Val) (a : Expr) (ca : ℕ),
    (∀ env, evalExpr env a = (.arr ys, ca)) →
    ∃ (e : Expr) (c : ℕ), ∀ env, evalExpr env e = (.arr (ys ++ xs), c)
  | [], ys, a, ca, ha => ⟨a, ca, by simpa using ha⟩
  | x :: xs, ys, a, ca, ha => by
    obtain ⟨e, c, he⟩ := exists_literal x
    obtain ⟨e', c', he'⟩ := exists_literal_append xs (ys ++ [x]) (.push a e)
      (ca + c + (Val.arr ys).bitLen + x.bitLen) fun env => by simp only [evalExpr, ha, he]
    exact ⟨e', c', by simpa using he'⟩

end

/-- A conditional runs the branch chosen by its test. -/
theorem runs_ite {cond : Expr} {t f : DetProg} {inp out : Val} {B : ℕ}
    (h : Runs (if (evalExpr (initEnv inp) cond).1.toBool then t else f) inp out B) :
    Runs (.ite cond t f) inp out ((evalExpr (initEnv inp) cond).2 + B) := by
  obtain ⟨n, hd, hout, hcost⟩ := h
  refine ⟨n + 1, ?_⟩
  have hs : stepDet (initCfg (.ite cond t f) inp) =
      (initCfg (if (evalExpr (initEnv inp) cond).1.toBool then t else f) inp).addCost
        (evalExpr (initEnv inp) cond).2 := by
    simp [stepDet, initCfg, Cfg.addCost]
  rw [Function.iterate_succ_apply, hs, stepDet_iter_addCost]
  refine ⟨hd, hout, ?_⟩
  show _ + (evalExpr (initEnv inp) cond).2 ≤ _
  omega

/-- **A finite table in front of a program.** Let the instances `i` in the finite list `S` have
distinct inputs `key i`. One program writes `val i` on the input `key i` for every `i` in `S`, and
gives the output of `P` on every other input. The bit cost of reading the table is at most a
constant times the length of the input. -/
theorem exists_prog_with_table {ι : Type*} (P : DetProg) {key : ι → Val} (val : ι → Val)
    (hkey : Function.Injective key) (S : List ι) :
    ∃ (P' : DetProg) (c : ℕ), (∀ i ∈ S, Runs P' (key i) (val i) (c * (key i).bitLen)) ∧
      ∀ i ∉ S, ∀ out B, Runs P (key i) out B → Runs P' (key i) out (c * (key i).bitLen + B) := by
  induction S with
  | nil => exact ⟨P, 0, by simp, fun i _ out B h => h.mono (by omega)⟩
  | cons s S ih =>
    obtain ⟨P', c, hin, hout⟩ := ih
    obtain ⟨k, ck, hk⟩ := exists_literal (key s)
    obtain ⟨v, cv, hv⟩ := exists_literal (val s)
    have htest : ∀ inp : Val, evalExpr (initEnv inp) (.eq (.var 0) k) =
        (if inp = key s then .int 1 else .int 0,
          inp.bitLen + ck + inp.bitLen + (key s).bitLen) := fun inp => by
      simp [evalExpr, hk, initEnv]
    have hcost : ∀ inp : Val, inp.bitLen + ck + inp.bitLen + (key s).bitLen + cv ≤
        (2 + ck + (key s).bitLen + cv) * inp.bitLen := fun inp => by
      have h1 := one_le_bitLen inp
      nlinarith [Nat.mul_le_mul_left (ck + (key s).bitLen + cv) h1]
    refine ⟨.ite (.eq (.var 0) k) (.assign 1 v) P', c + (2 + ck + (key s).bitLen + cv), ?_, ?_⟩
    · intro i hi
      by_cases his : i = s
      · subst his
        have hrun : Runs (.assign 1 v) (key i) (val i) cv := by
          refine ⟨1, ?_, ?_, ?_⟩ <;> simp [stepDet, initCfg, Cfg.done, hv, envSet]
        have h2 := runs_ite (cond := .eq (.var 0) k) (t := .assign 1 v) (f := P')
          (inp := key i) (out := val i) (B := cv) (by rw [htest]; simpa using hrun)
        refine h2.mono ?_
        rw [htest, add_mul]
        exact (hcost (key i)).trans (Nat.le_add_left _ _)
      · have hne : key i ≠ key s := fun e => his (hkey e)
        have hrun := hin i ((List.mem_cons.1 hi).resolve_left his)
        have h2 := runs_ite (cond := .eq (.var 0) k) (t := .assign 1 v) (f := P')
          (inp := key i) (out := val i) (by rw [htest]; simpa [hne] using hrun)
        refine h2.mono ?_
        rw [htest, add_mul]
        have := hcost (key i)
        simp only
        omega
    · intro i hi out B hP
      have his : i ≠ s := fun e => hi (e ▸ List.mem_cons_self)
      have hne : key i ≠ key s := fun e => his (hkey e)
      have hrun := hout i (fun h => hi (List.mem_cons_of_mem _ h)) out B hP
      have h2 := runs_ite (cond := .eq (.var 0) k) (t := .assign 1 v) (f := P')
        (inp := key i) (out := out) (by rw [htest]; simpa [hne] using hrun)
      refine h2.mono ?_
      rw [htest, add_mul]
      have := hcost (key i)
      simp only
      omega

end Graded.Paper.PackingMachine
