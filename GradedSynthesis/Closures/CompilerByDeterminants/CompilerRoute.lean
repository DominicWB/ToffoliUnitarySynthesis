import GradedSynthesis.Algo.CostXSetup
import GradedSynthesis.Algo.AlignX
import GradedSynthesis.Algo.Restart
import GradedSynthesis.Closures.CompilerByDeterminants.TestAndRetry
import GradedSynthesis.Closures.CompilerByDeterminants.RepeatedTrials
import GradedSynthesis.Closures.CompilerByDeterminants.PublicNumbers
import GradedSynthesis.Closures.Concentration.TargetsAtEveryDepth
import GradedSynthesis.Closures.OnlineBridge.Admissible
import Mathlib.Data.Stream.Init

/-!
# Classical compilation by test and retry

Proposition 8.2(i) and the classical algorithm of Theorem 2.2, for the algorithm of Section 8
itself: we repeat the choice of bases only for the matrix whose blocks fail the tests, we repeat
the rounding with all the bases kept, we test the operator norms by determinants and interpolation,
and we never start again from the beginning.

We count the bit operations for the whole calculation: we read the input to find its bit length,
calculate the numbers that depend only on the dimension and on the common denominator (`publicC`,
with the search for the irreducible polynomials), generate the random bits one by one, and write the
list we return.  Two operations have no charge of their own: reading an entry of a table that we
have already calculated, and adding stored exponents to find the length of a shift.  The charge for
the shift itself contains the size of the power of two.

The loops have no bound.  In `corrections` and `compileD` the number `m` is a bound on the number
of repetitions in each loop, and the statements hold for every `m`, with a bound on the expected
cost that does not depend on `m`.  By `Continues`, a run that returns a result with the bound `m` is
the same run with every larger bound, and the probability of not returning tends to zero.  For an
infinite sequence of random bits this is `runStream_continues`.

* `outs_search_tests`, `outs_searchDet_tests`: the bases we return satisfy the bounds of
  Section 8.1 on the operator norm and on the Frobenius norm of every target at every depth.
* `successive_corrections`: Proposition 8.2(i), with programs of the family that the compilation of
  a list in Proposition 8.2(ii) takes as its input.
* `repetitions`: Eq. (253) and the expected number of trials for the rounding.
* `classical_compilation`: the programs for Theorem 2.2.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded.Paper.CompilerRoute

open Graded.Algo Graded.Algo.X Graded.Exec Graded.Round Graded.Sec5 Graded.Depth Graded.Prog
open Graded.Upper Graded.Paper.TestAndRetry Graded.Paper.RepeatedTrials

/-! ### Runs on a given list of random bits -/

section Bits

variable {α : Type}

lemma runs_of_runBits : ∀ (r : Rnd α) (ω : List Bool) (a : α) (c : ℕ) (rest : List Bool),
    Rnd.runBits r ω = some (a, c, rest) → ∃ cs, ω = cs ++ rest ∧ Runs r cs a c
  | .ret b, ω, a, c, rest, h => by
    simp only [Rnd.runBits, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  | .coin k, [], a, c, rest, h => by simp [Rnd.runBits] at h
  | .coin k, b :: ω, a, c, rest, h => by
    obtain ⟨cs, rfl, h1⟩ := runs_of_runBits (k b) ω a c rest h
    exact ⟨b :: cs, rfl, b, cs, rfl, h1⟩
  | .tick t r, ω, a, c, rest, h => by
    simp only [Rnd.runBits, Option.map_eq_some_iff] at h
    obtain ⟨⟨a', c', rest'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨cs, rfl, h3⟩ := runs_of_runBits r ω a' c' rest' h1
    exact ⟨cs, rfl, c', rfl, h3⟩

lemma runBits_of_runs : ∀ (r : Rnd α) (cs : List Bool) (a : α) (c : ℕ) (rest : List Bool),
    Runs r cs a c → Rnd.runBits r (cs ++ rest) = some (a, c, rest)
  | .ret b, _, _, _, rest, ⟨rfl, rfl, rfl⟩ => rfl
  | .coin k, _, a, c, rest, ⟨b, cs, rfl, h⟩ => runBits_of_runs (k b) cs a c rest h
  | .tick t r, cs, a, _, rest, ⟨c, rfl, h⟩ => by
    simp only [Rnd.runBits, runBits_of_runs r cs a c rest h, Option.map_some]

/-- The same statement for a finite list `ω` of random bits that is long enough for the first
algorithm, of which it leaves the bits `rest` unread: the second algorithm returns the same result
after the same number of bit operations and leaves the same bits unread. -/
theorem runBits_continues {r r' : Rnd (Option α)} (h : Continues r r') {ω rest : List Bool} {a : α}
    {c : ℕ} (hr : Rnd.runBits r ω = some (some a, c, rest)) :
    Rnd.runBits r' ω = some (some a, c, rest) := by
  obtain ⟨cs, rfl, h1⟩ := runs_of_runBits r ω _ c rest hr
  exact runBits_of_runs r' cs _ c rest (h _ _ _ h1)

/-- **The run on an infinite sequence of random bits**: the result, the number of bit operations and
the sequence of the bits we have not read. -/
def runStream : Rnd α → Stream' Bool → α × ℕ × Stream' Bool
  | .ret a, s => (a, 0, s)
  | .coin k, s => runStream (k s.head) s.tail
  | .tick t r, s => ((runStream r s).1, t + (runStream r s).2.1, (runStream r s).2.2)

/-- On an infinite sequence we read only a finite initial part `cs`. -/
lemma runs_of_runStream : ∀ (r : Rnd α) (s : Stream' Bool),
    ∃ cs : List Bool, s = cs ++ₛ (runStream r s).2.2 ∧
      Runs r cs (runStream r s).1 (runStream r s).2.1
  | .ret _, _ => ⟨[], rfl, rfl, rfl, rfl⟩
  | .coin k, s => by
    obtain ⟨cs, h1, h2⟩ := runs_of_runStream (k s.head) s.tail
    refine ⟨s.head :: cs, ?_, s.head, cs, rfl, h2⟩
    rw [Stream'.cons_append_stream]
    exact (Stream'.eta s).symm.trans (congrArg (Stream'.cons s.head) h1)
  | .tick t r, s => by
    obtain ⟨cs, h1, h2⟩ := runs_of_runStream r s
    exact ⟨cs, h1, _, rfl, h2⟩

/-- A run with the random bits `cs` is the run on every infinite sequence that begins with `cs`. -/
lemma runStream_of_runs : ∀ (r : Rnd α) (cs : List Bool) (a : α) (c : ℕ) (s : Stream' Bool),
    Runs r cs a c → runStream r (cs ++ₛ s) = (a, c, s)
  | .ret _, _, _, _, _, ⟨rfl, rfl, rfl⟩ => rfl
  | .coin k, _, a, c, s, ⟨b, cs, rfl, h⟩ => runStream_of_runs (k b) cs a c s h
  | .tick t r, cs, a, _, s, ⟨c, rfl, h⟩ => by
    simp only [runStream, runStream_of_runs r cs a c s h]

/-- **The same statement for infinite sequences of random bits.**  If the first algorithm returns a
result `a` on the sequence `s`, then the second one returns the same result on `s`, after the same
number of bit operations and with the same unread bits.  The result depends only on a finite initial
part `cs` of `s`: on every sequence that begins with `cs` the second algorithm returns `a` after the
same number of bit operations, and it reads exactly the bits `cs`. -/
theorem runStream_continues {r r' : Rnd (Option α)} (h : Continues r r') {s : Stream' Bool} {a : α}
    (hs : (runStream r s).1 = some a) :
    runStream r' s = runStream r s ∧
      ∃ cs : List Bool, s = cs ++ₛ (runStream r s).2.2 ∧
        ∀ s', runStream r' (cs ++ₛ s') = (some a, (runStream r s).2.1, s') := by
  obtain ⟨cs, h1, h2⟩ := runs_of_runStream r s
  rw [hs] at h2
  have h3 := fun s' => runStream_of_runs r' cs (some a) _ s' (h _ _ _ h2)
  refine ⟨?_, cs, h1, h3⟩
  calc runStream r' s = runStream r' (cs ++ₛ (runStream r s).2.2) := congrArg _ h1
    _ = (some a, (runStream r s).2.1, (runStream r s).2.2) := h3 _
    _ = runStream r s := by rw [← hs]

end Bits

/-! ### One program -/

section Stage

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l}

/-- The successive corrections do not depend on how we calculate the tests. -/
lemma chainX_withPost {O : XSearch hl F} (t : SameTest O) (G : XStage O) (q : SamePost G) :
    ∀ (zs : List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))) (A : Mat (shp l) (kk l + 1)),
      ChainX (withPost t G q) A zs → ChainX G A zs
  | [], _, _ => trivial
  | _ :: zs, _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, chainX_withPost t G q zs _ h5⟩

section Replaced

variable {O : XSearch hl F} (t : SameTest O) (G : XStage O) (q : SamePost G)

/-- The lists of programs, clean blocks and targets we return with the new tests.  All the programs
are well formed: every leaf string is a valid leaf code. -/
lemma outs_replaced (m P : ℕ) (X : O.T (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (zs : List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))) (hX : O.rep _ X A) (hQ : G.Q A)
    (h : Rnd.Outs (stagesXL (withPost t G q) m P X) (some zs)) :
    zs.length = P ∧ ChainX G A zs ∧ ∀ z ∈ zs, WFDesc (kk l + 1) z.1 := by
  obtain ⟨h1, h2⟩ := outs_stagesXL (withPost t G q) m P X A zs hX hQ h
  refine ⟨h1, chainX_withPost t G q zs A h2, fun z hz => ?_⟩
  refine Bridge.stages_wf (withPost t G q) m P A (zs.map Prod.fst) hQ ?_ z.1
    (List.mem_map_of_mem hz)
  rw [← sim_stages (withPost t G q) m P X A hX hQ, ← map_stagesXL]
  exact Rnd.outs_map_of (f := Option.map (List.map Prod.fst)) h

/-- The expected cost with the new tests, from the bounds for one program and one target. -/
lemma ecost_replaced (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {Bst Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hst : ∀ A, G.Q A → Rnd.ecost (stage hl F (tcO (withTest O t)) (acO (withPost t G q)) m A) ≤
      Bst)
    (hrc : ∀ A x, G.Q A → (rcO G A x : ℝ) ≤ Brc) :
    Rnd.ecost (stagesX (withPost t G q) m P X) ≤ P * (Bst + Brc) :=
  stagesX_ecost (withPost t G q) m P (A := A) hX hQ hBrc hst fun A' x hA' _ => by
    rw [rcO_withPost]; exact hrc A' x hA'

lemma fail_replaced (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ A, G.Q A → Rnd.prob (stage hl F (tcO (withTest O t)) (acO (withPost t G q)) m A)
      (fun o => o = none) ≤ δ) :
    Rnd.prob (stagesX (withPost t G q) m P X) (fun o => o = none) ≤ P * δ :=
  stagesX_fail (withPost t G q) m P (A := A) hX hQ hδ0 hδ

lemma sim_replaced (m P : ℕ) (X : O.T (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (hX : O.rep _ X A) (hQ : G.Q A) :
    stagesX (withPost t G q) m P X = stages hl F (tcO (withTest O t)) (acO (withPost t G q))
      (rcO G) m P A :=
  sim_stages (withPost t G q) m P X A hX hQ

lemma sim_search_replaced (hO : kk l + 1 ≤ O.top) (m : ℕ) (X : O.T (kk l + 1))
    (A : Mat (shp l) (kk l + 1)) (hX : O.rep _ X A) :
    Rnd.map (Option.map (forget (withTest O t) (kk l + 1)))
        (searchX (withTest O t) m (kk l + 1) X) =
      search hl F (tcO (withTest O t)) m (kk l + 1) A :=
  sim_search (withTest O t) m (kk l + 1) X A hO hX

end Replaced

/-- **The bases we return pass both tests of Section 8.1 for every block of every matrix we
subdivide.**  If the matrix `A` at height `h` satisfies the bounds of its height, then so do all the
targets below it for the tree of bases we return: at every depth, the leaves included, both the
operator norm and the normalised Frobenius norm are bounded as in Eqs. (100) and (101). -/
theorem search_bothBounds (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ) :
    ∀ (h : ℕ) (A : Mat (shp l) h) (S : STree F h), ‖A‖ ≤ aS l h →
      tau ((shp l).dim h) A ≤ tauS l h → Rnd.Outs (search hl F tc m h A) (some S) →
        TargetBounds.BothBounds l h (basesT hl h S) A
  | 0, _, _, hA, hτ, _ => ⟨hA, hτ⟩
  | h + 1, _, S, hA, hτ, hS => by
    obtain ⟨hok, hch⟩ := outs_search_succ hl F tc m hS
    exact ⟨⟨hA, hτ⟩, fun c =>
      search_bothBounds hl F tc m h _ (S.2 c) (hok c).1 (hok c).2 (hch c)⟩

/-- **Every tree of bases we return passes the tests at all the subdivisions.**  Let `‖A‖ ≤ c` at
the root.  For every matrix we subdivide, all its blocks satisfy both the bound on the operator norm
and the bound on the normalised Frobenius norm at their depth, the leaves included (`BothBounds`,
Eqs. (100) and (101)).  In particular the bases are unitary and the operator norm is bounded at every
matrix we subdivide (`Fixed`), and the leaves satisfy the bound `2 λ` on the normalised Frobenius
norm that we use for the rounding (`LeafTau`). -/
lemma outs_search_tests (hl : 4095 ≤ l) (F : SeedFamily l)
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ) (m : ℕ) {A : Mat (shp l) (kk l + 1)}
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) {S : STree F (kk l + 1)}
    (hS : Rnd.Outs (search hl F tc m (kk l + 1) A) (some S)) :
    TargetBounds.BothBounds l (kk l + 1) (basesT hl _ S) A ∧
      Fixed (alS l) (aS l) (kk l + 1) (basesT hl _ S) A ∧
      LeafTau (alS l) (2 * lamS l 0) (kk l + 1) (basesT hl _ S) A := by
  obtain ⟨h1, h2⟩ := env_root hA
  obtain ⟨hF, hL⟩ := search_sound hl F tc m _ A S h1 h2 hS
  exact ⟨search_bothBounds hl F tc m _ A S h1 h2 hS, hF, LeafTau.mono (tauS_zero_le hl) hL⟩

/-- The successive corrections when we return only the programs. -/
lemma continues_stagesX {O : XSearch hl F} (G : XStage O) (m P : ℕ) (X : O.T (kk l + 1)) :
    Continues (stagesX G m P X) (stagesX G (m + 1) P X) := by
  rw [← map_stagesXL, ← map_stagesXL]
  exact Continues.bind (continues_stagesXL G m P X) rfl fun _ => Continues.refl _

/-- A larger number of repetitions continues a smaller one. -/
lemma continues_of_succ {α : Type} {r : ℕ → Rnd (Option α)}
    (h : ∀ m, Continues (r m) (r (m + 1))) {m m' : ℕ} (hm : m ≤ m') : Continues (r m) (r m') := by
  induction hm with
  | refl => exact Continues.refl _
  | step _ ih => exact ih.trans (h _)

end Stage

section Walsh

variable {l : ℕ} (hl : 4095 ≤ l)
include hl

/-- **The expected bit cost of `P` programs** found one after another. -/
lemma stagesDet_ecost (p S : ℕ) (hE : eB l (kk l + 1) ≤ Er l p S) (m P : ℕ)
    {X : TX l (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : (searchOps hl (Er l p S)).rep (kk l + 1) X A) (hA : Inv (Er l p S) A) :
    Rnd.ecost (stagesX (stageDet (hl := hl) hE) m P X) ≤
      (P : ℝ) * ((2 * Zb l p S ^ 214 : ℕ) : ℝ) := by
  have hZ4 := le_Zb hl p S
  have hZ1' := hZ1 hl p S
  have hK : 300 + Zb l p S ^ 150 ≤ Zb l p S ^ 151 := by
    have h1 : 1 ≤ Zb l p S ^ 150 := Nat.one_le_pow _ _ (by omega)
    have h2 : 4096 * Zb l p S ^ 150 ≤ Zb l p S * Zb l p S ^ 150 := Nat.mul_le_mul_right _ hZ4
    have h3 : Zb l p S * Zb l p S ^ 150 = Zb l p S ^ 151 := by ring
    omega
  have hR : 4 * resArith l (Er l p S) ≤ Zb l p S ^ 64 := by
    have h1 : resArith l (Er l p S) ≤ Zb l p S ^ 63 := Pb.mono hZ1' (pRes hl p S) (by norm_num)
    have h2 : 4096 * Zb l p S ^ 63 ≤ Zb l p S * Zb l p S ^ 63 := Nat.mul_le_mul_right _ hZ4
    have h3 : Zb l p S * Zb l p S ^ 63 = Zb l p S ^ 64 := by ring
    omega
  have h := ecost_replaced (sameTest hl (Er l p S)) (stageOps (hl := hl) hE) (samePost hE) m P
    (A := A) hX hA
    (Bst := ((Zb l p S ^ 151 : ℕ) : ℝ) * ((Zb l p S ^ 63 : ℕ) : ℝ))
    (Brc := ((Zb l p S ^ 64 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun A' hA' => stageDet_ecost hl p S hE m hA' hK)
    (fun A' x hA' => Nat.cast_le.2 ((rcO_le hl hE A' x hA').trans hR))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hnat : Zb l p S ^ 151 * Zb l p S ^ 63 + Zb l p S ^ 64 ≤ 2 * Zb l p S ^ 214 := by
    have h1 : Zb l p S ^ 64 ≤ Zb l p S ^ 214 := Nat.pow_le_pow_right hZ1' (by norm_num)
    have h4 : Zb l p S ^ 151 * Zb l p S ^ 63 = Zb l p S ^ 214 := by ring
    omega
  exact_mod_cast hnat

/-- **The probability that some loop rejects all its `m` draws**, so that we return no list.  A loop
that accepts its last draw does not count: it uses all its `m` repetitions and returns a result. -/
lemma stagesDet_fail {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (m P : ℕ)
    {X : TX l (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : (searchOps hl E).rep (kk l + 1) X A) (hA : Inv E A) :
    Rnd.prob (stagesX (stageDet (hl := hl) hE) m P X) (fun o => o = none) ≤
      P * (((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m) :=
  fail_replaced (sameTest hl E) (stageOps (hl := hl) hE) (samePost hE) m P (A := A) hX hA
    (by positivity)
    fun _ hA' => stage_fail' hl _ _ m hA'

omit hl in
/-- The common denominator is at least the denominator of the clean blocks. -/
lemma eB_le_Er (l p S : ℕ) : eB l (kk l + 1) ≤ Er l p S := le_max_right _ _

omit hl in
lemma Zb_pow_le (l S : ℕ) : Zb l 0 S ^ 215 ≤ (2 ^ l + S + 2) ^ 1290 := by
  have h := Zb_le_pow l 0 S
  rw [add_zero] at h
  generalize 2 ^ l + S + 2 = T at h ⊢
  generalize Zb l 0 S = Z at h ⊢
  have h1 : Z ^ 215 ≤ (T ^ 6) ^ 215 := Nat.pow_le_pow_left h 215
  rwa [← pow_mul, show 6 * 215 = 1290 from rfl] at h1

omit hl in
lemma cast_le_pow {a T j : ℕ} (h : a ≤ T ^ j) : (a : ℝ) ≤ (T : ℝ) ^ j := by exact_mod_cast h

omit hl in
lemma mul_pow_mono {a b T i j : ℕ} (h : a ≤ b) (hT : 1 ≤ T) (hij : i ≤ j) :
    a * T ^ i ≤ b * T ^ j := Nat.mul_le_mul h (Nat.pow_le_pow_right hT hij)

omit hl in
lemma cast_le_mul_pow {a C T j : ℕ} (h : a ≤ C * T ^ j) : (a : ℝ) ≤ (C : ℝ) * (T : ℝ) ^ j := by
  exact_mod_cast h

omit hl in
/-- The charges outside the loops, the list of `P` programs and the charges for the programs. -/
lemma total_le {Z P a : ℕ} (hZ : 4096 ≤ Z) (ha : a ≤ 4 * Z ^ 190) :
    a + (P + 1) + P * (2 * Z ^ 214) ≤ (P + 1) * Z ^ 215 := by
  have h1 : Z ^ 190 ≤ Z ^ 214 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 1 ≤ Z ^ 190 := Nat.one_le_pow _ _ (by omega)
  have h3 : 4096 * Z ^ 214 ≤ Z ^ 215 := by
    rw [show Z ^ 215 = Z * Z ^ 214 by ring]; exact Nat.mul_le_mul_right _ hZ
  generalize Z ^ 214 = Y at *
  generalize Z ^ 215 = T at *
  generalize Z ^ 190 = V at *
  nlinarith [Nat.zero_le P, Nat.mul_le_mul_left P (show 1 + 2 * Y ≤ T by omega)]

omit hl in
lemma succ_mul_le {Z P : ℕ} (hZ : 4096 ≤ Z) (hP : P ≤ Z) : (P + 1) * Z ^ 215 ≤ Z ^ 217 := by
  have h1 : P + 1 ≤ Z * Z := by nlinarith
  calc (P + 1) * Z ^ 215 ≤ Z * Z * Z ^ 215 := Nat.mul_le_mul_right _ h1
    _ = Z ^ 217 := by ring

/-- **The bases calculated with the tests by determinants pass both tests of Section 8.1.**  Let `X`
be the numerators of a target `A` with `‖A‖ ≤ c`.  For every tree `x` that we return with at most
`m` pairs of bases for each matrix, every target at every depth, the leaves included, satisfies both
the bound on the operator norm and the bound on the normalised Frobenius norm, Eqs. (100)
and (101). -/
theorem outs_searchDet_tests {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (m : ℕ) {X : TX l (kk l + 1)}
    {A : Mat (shp l) (kk l + 1)} (hX : (searchOps hl E).rep (kk l + 1) X A)
    (hA : ‖A‖ ≤ 2⁻¹ ^ 10) {x : XT (searchDet hl E) (kk l + 1)}
    (hx : Rnd.Outs (searchX (searchDet hl E) m (kk l + 1) X) (some x)) :
    TargetBounds.BothBounds l (kk l + 1)
      (basesT hl _ (forget (searchDet hl E) (kk l + 1) x)) A := by
  refine (outs_search_tests hl (walshFam l) (tcO (searchDet hl E)) m hA ?_).1
  have h1 := sim_search_replaced (sameTest hl E) (stageOps (hl := hl) hE).top_le m X A hX
  exact (congrArg (fun r => Rnd.Outs r (some (forget (searchDet hl E) (kk l + 1) x))) h1).mp
    (Rnd.outs_map_of (f := Option.map (forget (searchDet hl E) (kk l + 1))) hx)

/-! ### Proposition 8.2(i) -/

omit hl in
/-- The numerators of the input for the common denominator, from its bit length `S`. -/
def alignAt (l S : ℕ) (M : InMat ((shp l).dim (kk l + 1))) : Cnt (TX l (kk l + 1)) := do
  let E ← ErC l 0 S
  tab2C _ _ fun a b => dyNumC E (M a b)

omit hl in
/-- The bit operations of `corrections` outside the loops: reading the input, calculating the
numerators and the numbers for the tests, and writing the list of `P` results. -/
noncomputable def correctionsCost (l P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (S : ℕ) : ℕ :=
  (Paid.inputWidth M).cost + (alignAt l S M).cost + (publicC l (Er l 0 S)).cost + (P + 1)

omit hl in
/-- The successive corrections for an input `M` of bit length `S`. -/
noncomputable def correctionsAt (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1)))
    (S m : ℕ) : Rnd (Option (List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))) :=
  Rnd.tick (correctionsCost l P M S) (stagesXL (stageDet (hl := hl) (eB_le_Er l 0 S)) m P
    (alignAt l S M).val)

omit hl in
/-- **The successive corrections of Proposition 8.2(i)** for a complex dyadic matrix `M`: we read
`M` to find its bit length, write its entries with a common denominator, and then find `P` programs
one after another, each for the target `R_{j+1} = 2 (R_j - B_j)` given by the previous one.  Each
loop has at most `m` repetitions. -/
noncomputable def corrections (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1)))
    (m : ℕ) : Rnd (Option (List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))) :=
  correctionsAt hl P M (Paid.inputWidth M).val m

omit hl in
lemma corrections_eq (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (m : ℕ) :
    corrections hl P M m = Rnd.tick (correctionsCost l P M M.size)
      (stagesXL (stageDet (hl := hl) (eB_le_Er l 0 M.size)) m P (alignXC l M).val) := by
  rw [corrections, Paid.inputWidth_val]
  rfl

lemma correctionsCost_le (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) :
    ∃ a, correctionsCost l P M M.size = a + (P + 1) ∧ a ≤ 4 * Zb l 0 M.size ^ 190 := by
  have h1 := scan_cost hl 0 M (dim_root hl).le
  have h2 : (alignAt l M.size M).cost ≤ Zb l 0 M.size ^ 190 :=
    (alignXC_cost_le_Z hl M).trans (Nat.pow_le_pow_right (hZ1 hl 0 M.size) (by norm_num))
  have h3 := publicC_cost hl 0 M.size
  exact ⟨_, rfl, by omega⟩

/-- **Proposition 8.2(i), by test and retry.**  Let `d = 2^l` with `l ≥ 4095` and let `M` be a
complex dyadic `d × d` matrix with `‖M‖ ≤ c = 2^{-10}`.  For every number `P` of programs:

* every list we return has `P` entries, namely the programs `ω_j`, the numerators of their exact
  clean blocks `B_j` and the numerators of the targets `R_{j+1}`, which satisfy
  `‖R_j - B_j‖ ≤ c/4` and `R_{j+1} = 2 (R_j - B_j)` starting from `R_0 = M`, with one power of
  two as the denominator of all targets and twice this power for all blocks (`CorrW`);
* every program `ω_j` we return is well formed, that is, all its leaf strings are valid leaf codes
  (`WFDesc`).  It therefore belongs to the family of programs of Proposition 3.1, and for
  `P ≥ 1` we can use every list we return as the input of the compilation in Proposition 8.2(ii);
* a run that returns a list with at most `m` repetitions in each loop is the same for every
  larger bound, so that the bound only truncates the algorithm without a bound;
* the probability of not returning a list with at most `r + ⌈log₂ P⌉ + 3 l + 2` repetitions in
  each loop is at most `2^{-r}`;
* the expected number of bit operations, including those for reading the input and for writing
  the list, is at most `(P + 1) (d + |M| + 2)^{1290}` for every `m`, where `|M|` is the bit length
  of the input. -/
theorem successive_corrections (M : InMat ((shp l).dim (kk l + 1))) (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10)
    (P : ℕ) :
    (∀ m zs, Rnd.Outs (corrections hl P M m) (some zs) →
      zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs ∧
        ∀ z ∈ zs, WFDesc (kk l + 1) z.1) ∧
    (∀ m m', m ≤ m' → Continues (corrections hl P M m) (corrections hl P M m')) ∧
    (∀ r m, r + capL l P ≤ m →
      Rnd.prob (corrections hl P M m) (fun o => o = none) ≤ (1 / 2) ^ r) ∧
    (∀ m, Rnd.ecost (corrections hl P M m) ≤
      ((P : ℝ) + 1) * ((2 ^ l + M.size + 2 : ℕ) : ℝ) ^ 1290) := by
  have hE : eB l (kk l + 1) ≤ Er l 0 M.size := eB_le_Er l 0 M.size
  have hX := alignXC_rep hl M
  have hA := inv_tgtIn M hM
  simp only [corrections_eq]
  refine ⟨fun m zs h => ?_, fun m m' hm => ?_, fun r m hm => ?_, fun m => ?_⟩
  · have h1 : Rnd.Outs (stagesXL (stageDet (hl := hl) hE) m P (alignXC l M).val) (some zs) := h
    obtain ⟨h2, h3, h4⟩ := outs_replaced (sameTest hl _) (stageOps (hl := hl) hE) (samePost hE) m P
      _ (tgtIn M) zs hX hA h1
    exact ⟨h2, corrW_of_chainX hE zs _ _ hX h3, h4⟩
  · exact Continues.tick (continues_of_succ
      (r := fun m => stagesXL (stageDet (hl := hl) hE) m P (alignXC l M).val)
      (fun m => continues_stagesXL _ m P _) hm) _
  · refine (prob_stagesXL_none (stageDet (hl := hl) hE) m P _).le.trans ?_
    refine (stagesDet_fail hl hE m P hX hA).trans ?_
    have h2 := capL_spec hl P
    have h3 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ r * (1 / 2) ^ capL l P := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hr : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
    have hn : (0 : ℝ) ≤ (P : ℝ) * ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) := by positivity
    calc (P : ℝ) * (((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m)
        = (P : ℝ) * ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ m := by ring
      _ ≤ (P : ℝ) * ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) *
            ((1 / 2) ^ r * (1 / 2) ^ capL l P) := mul_le_mul_of_nonneg_left h3 hn
      _ = (1 / 2) ^ r *
            ((P : ℝ) * (((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ capL l P)) := by ring
      _ ≤ (1 / 2) ^ r * (1 / 2) := mul_le_mul_of_nonneg_left h2 hr
      _ ≤ (1 / 2) ^ r := by linarith
  · obtain ⟨a, ha, ha'⟩ := correctionsCost_le hl P M
    have h1 : Rnd.ecost (Rnd.tick (correctionsCost l P M M.size)
        (stagesXL (stageDet (hl := hl) hE) m P (alignXC l M).val)) =
        ((correctionsCost l P M M.size : ℕ) : ℝ) +
          Rnd.ecost (stagesX (stageDet (hl := hl) hE) m P (alignXC l M).val) := by
      rw [← ecost_stagesXL]; rfl
    refine h1.le.trans ?_
    rw [ha]
    have h2 := stagesDet_ecost hl 0 M.size hE m P hX hA
    have h3 := total_le (P := P) (le_Zb hl 0 M.size) ha'
    have h4 : (P + 1) * Zb l 0 M.size ^ 215 ≤ (P + 1) * (2 ^ l + M.size + 2) ^ 1290 :=
      Nat.mul_le_mul_left _ (Zb_pow_le l M.size)
    have h5 := cast_le_mul_pow (h3.trans h4)
    rw [Nat.cast_add, Nat.cast_mul P, Nat.cast_add P 1, Nat.cast_one] at h5
    exact (add_le_add_right h2 _).trans h5

/-- **Eq. (253) and the trials of the rounding, for this algorithm.**  Let `A` be a
target with `‖A‖ ≤ c`, given exactly with the denominator `2^E`, where `2^E` is at least the
denominator `2^eB` of the clean blocks. A smaller denominator can be enlarged to such a power.

* When we count only the pairs of bases, the choice of the bases is the algorithm `pairSearch`,
  and the expected number of pairs is at most `2 ∑_{ℓ=0}^{k} (d/z_ℓ)² ≤ 2 (k + 1) (d/z_k)²`.
* For every choice of bases `S` that we obtain, when we count only the trials, the rounding of the
  leaves is the algorithm `trials`, and the expected number of trials is at most two. -/
theorem repetitions {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (m : ℕ) {X : TX l (kk l + 1)}
    {A : Mat (shp l) (kk l + 1)} (hX : (searchOps hl E).rep (kk l + 1) X A) (hA : Inv E A) :
    quiet (pairSearch hl (walshFam l) m (kk l + 1) A) =
        quiet (Rnd.map (Option.map (forget (searchDet hl E) (kk l + 1)))
          (searchX (searchDet hl E) m (kk l + 1) X)) ∧
      Rnd.ecost (pairSearch hl (walshFam l) m (kk l + 1) A) ≤
        2 * ∑ ℓ ∈ Finset.range (kk l + 1), (((2 ^ l : ℕ) : ℝ) / zdim l ℓ) ^ 2 ∧
      2 * ∑ ℓ ∈ Finset.range (kk l + 1), (((2 ^ l : ℕ) : ℝ) / zdim l ℓ) ^ 2 ≤
        2 * ((kk l : ℝ) + 1) * (((2 ^ l : ℕ) : ℝ) / zdim l (kk l)) ^ 2 ∧
      ∀ S, Rnd.Outs (search hl (walshFam l) (tcO (searchDet hl E)) m (kk l + 1) A) (some S) →
        quiet (RepeatedTrials.trials hl (walshFam l) m S A) =
            quiet (rootLoop hl (walshFam l) (acO (stageDet (hl := hl) hE)) m S A) ∧
          Rnd.ecost (RepeatedTrials.trials hl (walshFam l) m S A) ≤ 2 := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  obtain ⟨h1, h2⟩ := pairs_le hl (walshFam l) hP m hA.1
  refine ⟨?_, h1, h2, fun S hS => ⟨quiet_trials hl _ _ m S A, ?_⟩⟩
  · have h3 := sim_search_replaced (sameTest hl E) (stageOps (hl := hl) hE).top_le m X A hX
    exact (quiet_pairSearch hl _ _ m _ A).trans (congrArg quiet h3.symm)
  · obtain ⟨-, h3, h4⟩ := outs_search_tests hl _ _ m hA.1 hS
    exact trials_le hl _ h3 h4 (dyl_root hl hA S) m

end Walsh

/-! ### Theorem 2.2 -/

section Compile

/-- The number `2^{k+1}` of programs for the accuracy `2^{-p}`. -/
def programsC (p : ℕ) : Cnt ℕ := do
  let k ← kOfC p
  let k1 ← addN k 1
  Gen.pow2C k1

lemma programsC_val (p : ℕ) : (programsC p).val = 2 ^ (kOf p + 1) := by
  simp only [programsC, val_bind, kOfC_val, addN_val, Gen.pow2C_val]

/-- The initial target, from the bit length `S` of the input. -/
def setupAt (N p : ℕ) (M : InMat N) (S : ℕ) : Cnt (TX (lN N) (kk (lN N) + 1)) := do
  let q ← qOfC N
  let E ← ErC q p S
  let X ← initXC N p M E
  pure (castD (rkcard_Ix (shp (lN N)) (kk (lN N) + 1)).symm X)

/-- The bit operations of `compileD` outside the loops: reading the input, calculating the number of
programs, the initial target and the numbers for the tests, and writing the list of programs. -/
noncomputable def compileCost (N p : ℕ) (M : InMat N) (S : ℕ) : ℕ :=
  (Paid.inputWidth M).cost + (programsC p).cost + (setupAt N p M S).cost +
    (publicC (lN N) (Er (lN N) p S)).cost + ((programsC p).val + 1)

/-- The classical algorithm for an input `M` of bit length `S`. -/
noncomputable def compileAt (N p : ℕ) (M : InMat N) (S m : ℕ) : Rnd (Option (Out N)) :=
  Rnd.tick (compileCost N p M S) (Rnd.bind (stagesX
    (stageDet (hl := hlN N) (eB_le_Er (lN N) p S)) m (programsC p).val (setupAt N p M S).val)
    fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))

/-- **The classical algorithm of Theorem 2.2**: we read the input to find its bit length, calculate
the initial target, and then find the `2^{k+1}` programs of the successive corrections, by test and
retry with at most `m` repetitions in each loop. -/
noncomputable def compileD (N p : ℕ) (M : InMat N) (m : ℕ) : Rnd (Option (Out N)) :=
  compileAt N p M (Paid.inputWidth M).val m

lemma compileD_eq (N p : ℕ) (M : InMat N) (m : ℕ) :
    compileD N p M m = Rnd.tick (compileCost N p M M.size) (Rnd.bind (stagesX
      (stageDet (hl := hlN N) (eB_le_Er (lN N) p M.size)) m (2 ^ (kOf p + 1))
        (setupXC N p M).val)
      fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _))) := by
  rw [compileD, Paid.inputWidth_val, compileAt, programsC_val]
  rfl

/-- The number of programs is at most linear in `p`, and its calculation is polynomial. -/
lemma programsC_cost (N : ℕ) {p S : ℕ} (hp : 1 ≤ p) : 2 ^ (kOf p + 1) ≤ Zb (lN N) p S ∧
    (programsC p).cost ≤ Zb (lN N) p S ^ 190 := by
  have hl : 4095 ≤ lN N := hlN N
  have hP : 2 ^ (kOf p + 1) ≤ Zb (lN N) p S := by
    have h8 := two_pow_kOf_le hp
    have h8' : 8 ≤ (2 ^ lN N) ^ 5 :=
      (small_le hl (by norm_num)).trans (Nat.le_self_pow (by norm_num) _)
    have h9 : 8 * p ≤ Zb (lN N) p S := by
      unfold Zb
      calc 8 * p ≤ 8 * (p + S + 2) := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ h8'
    omega
  refine ⟨hP, ?_⟩
  have hZ := hZ2 hl p S
  have hk : kOf p + 1 < 2 ^ (kOf p + 1) := Nat.lt_two_pow_self
  have hk2 : 2 ^ (kOf p + 1) ≤ 2 ^ (kOf p + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b1 : Pb (Zb (lN N) p S) (kOf p + 2) 1 := by unfold Pb; rw [pow_one]; omega
  have c1 := kOfC_cost_le p
  have c2 : Exec.cN (kOf p) 1 ≤ cB (kOf p + 2) := cN_le_cB (by omega) (by omega)
  have c3 : (Gen.pow2C (kOf p + 1)).cost ≤ (kOf p + 2) * cB (kOf p + 2) :=
    (Gen.pow2C_cost_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have hb := pB hl p S b1
  have hp6 := (pp hl p S).add hZ (pc hl p S (c := 6) (by norm_num))
  have hp4 := pB hl p S ((pp hl p S).add hZ (pc hl p S (c := 4) (by norm_num)))
  have h1 := (((pc hl p S (c := 3) (by norm_num)).mul hp6).mul hp4).add hZ
    (hb.add hZ (b1.mul hb))
  refine Pb.le ?_ (Pb.mono (hZ1 hl p S) h1 (by norm_num))
  simp only [programsC, cost_bind, kOfC_val, addN_val, addN_cost]
  omega

lemma compileCost_le {N p : ℕ} (hp : 1 ≤ p) (M : InMat N) :
    ∃ a, compileCost N p M M.size = a + (2 ^ (kOf p + 1) + 1) ∧
      a ≤ 4 * Zb (lN N) p M.size ^ 190 := by
  have hl : 4095 ≤ lN N := hlN N
  have hq : qOf N = lN N := (Fintype.card_fin _).symm
  have h1 := scan_cost hl p M (by
    rw [← hq]; exact (Nat.le_pow_clog (by norm_num) N).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
  have h2 := (programsC_cost N (S := M.size) hp).2
  have h3 : (setupAt N p M M.size).cost ≤ Zb (lN N) p M.size ^ 190 := by
    have h := setupXC_cost_le_Z N p M
    rw [hq] at h
    exact h.trans (Nat.pow_le_pow_right (hZ1 hl p M.size) (by norm_num))
  have h4 := publicC_cost hl p M.size
  refine ⟨_, by rw [compileCost, programsC_val], by omega⟩

/-- The number of subdivided matrices for all the programs is polynomial. -/
lemma programs_nodes_le {N p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p) :
    2 ^ (kOf p + 1) * (nodes (lN N) (kk (lN N) + 1) + 1) ≤ Algo.cN ^ 4 * (N + p + 2) ^ 4 := by
  have hn := nodes_le3 (hlN N)
  have hD := two_pow_qOf_le hN
  rw [← cN_def] at hD
  rw [Fintype.card_fin] at hn
  have hP := two_pow_kOf_le hp
  have hc16 := sixteen_le_cN
  have hc : 1 ≤ Algo.cN * N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : nodes (lN N) (kk (lN N) + 1) + 1 ≤ 2 * (Algo.cN * N) ^ 3 := by
    rw [lN, Fintype.card_fin]
    have h3 : (2 ^ qOf N) ^ 3 ≤ (Algo.cN * N) ^ 3 := Nat.pow_le_pow_left hD 3
    have h4 : 1 ≤ (Algo.cN * N) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc 2 ^ (kOf p + 1) * (nodes (lN N) (kk (lN N) + 1) + 1)
      ≤ (8 * p) * (2 * (Algo.cN * N) ^ 3) := Nat.mul_le_mul hP h2
    _ = 16 * Algo.cN ^ 3 * (p * N ^ 3) := by ring
    _ ≤ Algo.cN * Algo.cN ^ 3 * ((N + p + 2) * (N + p + 2) ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hc16)
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3))
    _ = Algo.cN ^ 4 * (N + p + 2) ^ 4 := by ring

/-- **The classical part of Theorem 2.2, by test and retry.**  There are constants such that for all
`N ≥ 2` and `p ≥ 1` and every complex dyadic `M` with `‖M - U₀‖ ≤ 2^{-p-6}` for some unitary `U₀`:

* the expected number of bit operations, including those for reading the input and for writing
  the list, is polynomial in `N`, `p` and the bit length of `M`, with the same bound for every
  number `m` of repetitions we allow in each loop;
* the probability of not returning a list of programs is at most a polynomial in `N` and `p` times
  `2^{-m}`;
* a run that returns a list is the same for every larger number of repetitions;
* for every list of programs we return, the amplified circuit built from the selection circuit
  `selX N p o` satisfies the bounds of Theorem 2.2 and has diamond error at most `2^{-p}` for every
  unitary `U` with `‖M - U‖ ≤ 2^{-p-6}` (`SoundAt`). -/
theorem classical_compilation :
    ∃ (C Cw : ℝ) (k : ℕ), 0 < C ∧ 0 < Cw ∧
      ∀ (N p : ℕ) (M : InMat N), 2 ≤ N → 1 ≤ p →
      ∀ U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
        (∀ m : ℕ, Rnd.ecost (compileD N p M m) ≤ C * ((N + p + M.size + 2 : ℕ) : ℝ) ^ k) ∧
        (∀ m : ℕ, Rnd.prob (compileD N p M m) (fun o => o = none) ≤
          C * ((N + p + 2 : ℕ) : ℝ) ^ k * (1 / 2) ^ m) ∧
        (∀ m m', m ≤ m' → Continues (compileD N p M m) (compileD N p M m')) ∧
        (∀ (m : ℕ) (o : Out N), Rnd.Outs (compileD N p M m) (some o) →
          SoundAt Level.KX Cw p M.val U₀ o
            (Fintype.card (Level.RtSel.TWRt (lN N) (kOf p + 1))) (selX N p o)) := by
  have hc16 := sixteen_le_cN
  obtain ⟨C, hC⟩ : ∃ C, C = Algo.cN ^ 1085 := ⟨_, rfl⟩
  have hC4 : Algo.cN ^ 4 ≤ C := by
    rw [hC, show 1085 = 4 + 1081 from rfl, pow_add]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hC0 : 0 < C := lt_of_lt_of_le (Nat.pow_pos (by omega)) hC4
  refine ⟨(C : ℝ), Kup (Level.KX.toScheme Level.selectFor_KX), 1302,
    Nat.cast_pos.2 hC0, Kup_pos _, fun N p M hN hp U₀ hU₀ hM => ?_⟩
  have hl : 4095 ≤ lN N := hlN N
  have hE : eB (lN N) (kk (lN N) + 1) ≤ Er (lN N) p M.size := eB_le_Er (lN N) p M.size
  have hX := setupXC_rep N p M
  have hA := inv_trX M hU₀ hM
  have hsim : ∀ m, compileD N p M m = compileG (compileCost N p M M.size)
      (tcO (searchDet hl (Er (lN N) p M.size))) (acO (stageDet (hl := hl) hE))
      (rcO (stageOps (hl := hl) hE)) p (trX N p M) m := fun m => by
    have h := sim_replaced (sameTest hl _) (stageOps (hl := hl) hE) (samePost hE) m
      (2 ^ (kOf p + 1)) _ (trX N p M) hX hA
    rw [compileD_eq]
    exact congrArg (fun r => Rnd.tick (compileCost N p M M.size) (Rnd.bind r
      fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))) h
  refine ⟨fun m => ?_, fun m => ?_, fun m m' hm => ?_, fun m o ho => ?_⟩
  · have h1 : Rnd.ecost (compileD N p M m) = ((compileCost N p M M.size : ℕ) : ℝ) +
        Rnd.ecost (stagesX (stageDet (hl := hl) hE) m (2 ^ (kOf p + 1)) (setupXC N p M).val) := by
      rw [compileD_eq]; exact ecost_map _ _ _
    obtain ⟨a, ha, ha'⟩ := compileCost_le hp M
    have h2 := stagesDet_ecost hl p M.size hE m (2 ^ (kOf p + 1)) hX hA
    have hZ4 := le_Zb hl p M.size
    have hP := (programsC_cost N (S := M.size) hp).1
    have hZb : Zb (lN N) p M.size ≤ Algo.cN ^ 5 * (N + p + M.size + 2) ^ 6 := Zb_le (by omega)
    have h4 : Zb (lN N) p M.size ^ 217 ≤ C * (N + p + M.size + 2) ^ 1302 := by
      calc Zb (lN N) p M.size ^ 217 ≤ (Algo.cN ^ 5 * (N + p + M.size + 2) ^ 6) ^ 217 :=
            Nat.pow_le_pow_left hZb 217
        _ = C * (N + p + M.size + 2) ^ 1302 := by rw [hC, mul_pow, ← pow_mul, ← pow_mul]
    have h5 := total_le (P := 2 ^ (kOf p + 1)) hZ4 ha'
    have h6 := succ_mul_le hZ4 hP
    have h7 := cast_le_mul_pow (h5.trans (h6.trans h4))
    rw [h1, ha]
    rw [Nat.cast_add, Nat.cast_mul (2 ^ (kOf p + 1))] at h7
    exact (add_le_add_right h2 _).trans h7
  · rw [hsim]
    refine (compileG_fail _ _ _ _ p _ hE hA m).trans ?_
    have h1 := programs_nodes_le (N := N) (p := p) (by omega) hp
    have h2 : Algo.cN ^ 4 * (N + p + 2) ^ 4 ≤ C * (N + p + 2) ^ 1302 :=
      mul_pow_mono hC4 (by omega) (by norm_num)
    have h3 := cast_le_mul_pow (h1.trans h2)
    rw [Nat.cast_mul] at h3
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  · rw [compileD_eq, compileD_eq]
    exact Continues.tick (Continues.bind
      (k := fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))
      (k' := fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))
      (continues_of_succ
        (r := fun m => stagesX (stageDet (hl := hl) hE) m (2 ^ (kOf p + 1)) (setupXC N p M).val)
        (fun m => continues_stagesX _ m _ _) hm) rfl fun _ => Continues.refl _) _
  · rw [hsim] at ho
    exact compileG_sound M hN hp hU₀ hM _ _ _ _ m o ho

end Compile

end Graded.Paper.CompilerRoute
