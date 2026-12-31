import GradedSynthesis.Closures.BitMachine.Compiler.EmitKit

/-!
# Programs that start from several calculated values

Some of our programs expect their inputs in several registers. We calculate these inputs one after
another, keep each in its register, and then run the program.

* `Load`, `loadAll`: the values with their registers, and the program that calculates them first;
* `Gen.ofLoads`: the resulting program has a polynomial running time.
-/

namespace Graded.Paper.SuppliedListMachine

open CompileV3 BitWhile

/-- A value that we calculate before we run a program, and its register. -/
structure Load.{u} (Γ : GenCtx.{u}) where
  /-- The register of the value. -/
  reg : ℕ
  /-- The value. -/
  val : Γ.X → Val
  /-- The program that calculates the value. -/
  gen : Gen Γ val

/-- We calculate all values, then run the program `p`. The registers from `off` are free. -/
def loadAll {Γ : GenCtx} (off : ℕ) (p : DetProg) : List (Load Γ) → DetProg
  | [] => p
  | l :: ls => callProg l.gen.prog 0 l.reg off ;; loadAll off p ls

private theorem loadAll_spec {Γ : GenCtx} {f : Γ.X → Val} {off : ℕ} (h0 : 0 < off) {p : DetProg} :
    ∀ (ls done : List (Load Γ)), (∀ l ∈ ls, l.reg ≠ 0 ∧ l.reg < off) →
      (∀ l ∈ done, l.reg < off) → ((done ++ ls).map Load.reg).Nodup →
      (∃ B, Small Γ B ∧ ∀ x, DetSpec p (fun e => ∀ l ∈ done ++ ls, e l.reg = l.val x)
        (fun _ e' => e' 1 = f x) (fun _ => B x)) →
      ∃ B, Small Γ B ∧ ∀ x, DetSpec (loadAll off p ls)
        (fun e => e 0 = Γ.input x ∧ ∀ l ∈ done, e l.reg = l.val x)
        (fun _ e' => e' 1 = f x) (fun _ => B x)
  | [], done, _, _, _, ⟨B, hB, h⟩ => ⟨B, hB, fun x => detSpec_weaken (h x)
      (fun _ he l hl => he.2 l (by simpa using hl)) (fun _ _ _ hp _ => hp) fun _ _ => le_rfl⟩
  | l :: ls, done, h1, h2, h3, h => by
    have hl := h1 l (List.mem_cons_self ..)
    have h3' : (((done ++ [l]) ++ ls).map Load.reg).Nodup := by simpa using h3
    obtain ⟨B, hB, hs⟩ := loadAll_spec h0 ls (done ++ [l])
      (fun l' hl' => h1 l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => (List.mem_append.1 hl').elim (h2 l') fun h' => by
        rw [List.mem_singleton.1 h']; exact hl.2) h3' (by simpa using h)
    obtain ⟨k, hk⟩ := l.gen.spec_exists
    have hd : ∀ l' ∈ done, l'.reg ≠ l.reg := fun l' hl' he => by
      rw [List.map_append, List.nodup_append] at h3
      exact h3.2.2 _ (List.mem_map_of_mem hl') _ (List.mem_map_of_mem (List.mem_cons_self ..)) he
    refine ⟨fun x => 1 + (2 + (Γ.input x).bitLen + polyBd k (Γ.size x) + (l.val x).bitLen) + B x,
      Small.add (Small.add (Small.const 1) (Small.add (Small.add (Small.add (Small.const 2) Γ.small)
        ⟨k, fun _ => le_rfl⟩) l.gen.small)) hB, fun x => ?_⟩
    refine detSpec_seq_const (detSpec_weaken (callProg_frame (hk x) 0 l.reg off
      (fun e => e 0 = Γ.input x ∧ ∀ l' ∈ done, e l'.reg = l'.val x) ?_)
      (fun _ h => ⟨h.1, h⟩) (fun _ _ _ hp _ => hp) fun _ _ => le_rfl) (hs x)
      (fun _ _ _ hp _ => ⟨hp.2.1, fun l' hl' => ?_⟩) (fun _ _ _ _ _ hp _ _ => hp)
    · intro e e' hfr ⟨he, hed⟩
      exact ⟨by rw [hfr 0 h0 hl.1.symm, he], fun l' hl' => by
        rw [hfr _ (h2 l' hl') (hd l' hl'), hed l' hl']⟩
    · rcases List.mem_append.1 hl' with h' | h'
      · exact hp.2.2 l' h'
      · rw [List.mem_singleton.1 h']
        exact hp.1

/-- **A program that expects several calculated values** has polynomial running time if the values
have. -/
def _root_.Graded.CompileV3.Gen.ofLoads {Γ : GenCtx} {f : Γ.X → Val} (off : ℕ)
    (ls : List (Load Γ)) (p : DetProg) (h0 : 0 < off)
    (hreg : ∀ l ∈ ls, l.reg ≠ 0 ∧ l.reg < off) (hnd : (ls.map Load.reg).Nodup)
    (hp : ∃ B, Small Γ B ∧ ∀ x, DetSpec p (fun e => ∀ l ∈ ls, e l.reg = l.val x)
      (fun _ e' => e' 1 = f x) (fun _ => B x)) : Gen Γ f :=
  .ofSmallSpec (loadAll off p ls) (by
    obtain ⟨B, hB, h⟩ := loadAll_spec h0 ls [] hreg (by simp) (by simpa using hnd)
      (by simpa using hp)
    exact ⟨B, hB, fun x => detSpec_weaken (h x) (fun _ he => ⟨he, by simp⟩)
      (fun _ _ _ hp _ => hp) fun _ _ => le_rfl⟩)

end Graded.Paper.SuppliedListMachine
