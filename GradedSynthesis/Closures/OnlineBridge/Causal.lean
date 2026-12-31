import GradedSynthesis.Closures.BitMachine.Compiler.UniformCompiler
import GradedSynthesis.Closures.OnlineBridge.Precision

/-! Corrections that depend only on the outcomes seen so far, and the cost of repeated calls of the
evaluator. `Stepper.lean` bounds the total classical computation during one execution. -/
open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded.CompileV3.Bridge
open BitWhile

private lemma shorter {α : Type} {xs ys : List α} {i j : ℕ}
    (h : xs.take j = ys.take j) (hij : i ≤ j) : xs.take i = ys.take i := by
  simpa [List.take_take, min_eq_left hij] using congrArg (List.take i) h

private lemma same_at {α : Type} {xs ys : List α} {i j : ℕ}
    (h : xs.take j = ys.take j) (hij : i < j) (d : α) : xs.getD i d = ys.getD i d := by
  have e : (xs.take j)[i]? = (ys.take j)[i]? := by rw [h]
  rw [List.getElem?_take_of_lt hij, List.getElem?_take_of_lt hij] at e
  simp [List.getD, e]

theorem actions_prefix {ι : Type*} [DecidableEq ι] (D : CircuitDesc ι)
    (x y : List (List Bool)) (off n : ℕ) (hn : n ≤ D.numSites)
    (h : x.take (off + n) = y.take (off + n)) :
    (D.evalActionsAux x off).take n = (D.evalActionsAux y off).take n := by
  induction D generalizing off n with
  | gates => rfl
  | feed =>
    cases n with
    | zero => simp
    | succ n =>
      have he := same_at (i := off) h (by omega) []
      have hp := shorter (i := off) h (by omega)
      simp only [CircuitDesc.evalActionsAux, he, hp]
  | tele =>
    cases n with
    | zero => simp
    | succ n =>
      have he := same_at (i := off) h (by omega) []
      simp only [CircuitDesc.evalActionsAux, he]
  | seq a b ha hb =>
    simp only [CircuitDesc.numSites] at hn
    simp only [CircuitDesc.evalActionsAux]
    by_cases hi : n ≤ a.numSites
    · rw [List.take_append_of_le_length (by rw [CircuitDesc.length_evalActionsAux]; exact hi),
        List.take_append_of_le_length (by rw [CircuitDesc.length_evalActionsAux]; exact hi)]
      exact ha off n hi h
    · have he := ha off a.numSites le_rfl (shorter h (by omega))
      rw [List.take_of_length_le (by rw [CircuitDesc.length_evalActionsAux]),
          List.take_of_length_le (by rw [CircuitDesc.length_evalActionsAux])] at he
      have he' := hb (off+a.numSites) (n-a.numSites) (by omega) (by
        rw [show off+a.numSites+(n-a.numSites) = off+n by omega]
        exact h)
      rw [List.take_append, List.take_append, he, CircuitDesc.length_evalActionsAux, he']

/-- The unobserved suffix is filled solely from public widths. -/
def padded {ι : Type*} {D : CircuitDesc ι} (fr : FullRecord D) (n : ℕ) : FullRecord D where
  hist := fr.hist.take n ++ (D.siteWidths.drop n).map fun w => List.replicate w false
  valid := by simp [List.map_take, fr.valid, Function.comp_def]

theorem padded_prefix {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι}
    (fr : FullRecord D) (n : ℕ) (hn : n ≤ D.numSites) :
    (padded fr n).allActions.take n = fr.allActions.take n := by
  refine actions_prefix D _ _ 0 n hn ?_
  simp only [Nat.zero_add, padded]
  rw [List.take_append_of_le_length (by simp [fr.length_hist, hn])]
  simp

/-- Bound all controller invocations together. At step i the record is available
through i, and its unobserved part is determined by the description. -/
theorem replay {N : ℕ} {d : CompilerOutput N} {y : Val} {e : DetProg} {B : ℕ}
    (hs : d.desc.numSites ≤ B)
    (hc : ∀ fr : FullRecord d.desc, Runs e (fullReqVal y fr) (gateListsVal fr.allActions) B)
    (fr : FullRecord d.desc) :
    (∀ i : Fin d.desc.numSites,
      let p := padded fr (i.val + 1)
      Runs e (fullReqVal y p) (gateListsVal p.allActions) B ∧
      p.allActions.take (i.val + 1) = fr.allActions.take (i.val + 1)) ∧
    (∑ _i : Fin d.desc.numSites, B) ≤ B ^ 2 := by
  refine ⟨fun i => ⟨hc _, padded_prefix _ _ i.isLt⟩, ?_⟩
  simpa [sq] using Nat.mul_le_mul_right B hs

/-- Conversion of the common-grid bounded input into the machine's signed codec. -/
def encode {N : ℕ} (M : Algo.InMat N) : DyadicMat N :=
  fun i j => ⟨(M i j).re.num, (M i j).im.num, (M i j).re.exp⟩

theorem encode_size {N : ℕ} (M : Algo.InMat N) : (encode M).maxBitLen ≤ M.size + 1 := by
  unfold DyadicMat.maxBitLen
  refine Finset.sup_le fun ij _ => ?_
  have h := M.size_le ij.1 ij.2
  simp only [encode, DyadicC.coordBitLen, Algo.DyC.size, Algo.Dy.size] at h ⊢
  omega

theorem encode_val {N : ℕ} (M : Algo.InMat N)
    (h : ∀ i j, (M i j).re.exp = (M i j).im.exp) : (encode M).toMat = M.val := by
  ext i j
  simp only [DyadicMat.toMat, Matrix.of_apply, encode, DyadicC.toComplex, Algo.InMat.val,
    Algo.DyC.val, Algo.Dy.val, h i j]
  rw [← Complex.re_add_im (⟨_, _⟩ : ℂ)]
  simp [add_div, div_mul_eq_mul_div]

theorem machine_two_parameters :
    ∃ (a : RandomProg) (k : ℕ), ∀ N p : ℕ, 2 ≤ N → 1 ≤ p →
      ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
        ∃ M : Algo.InMat N, M.size ≤ Nat.clog 2 N + p + 7 ∧
          (encode M).toMat = M.val ∧ (encode M).Near p U ∧
          termProb a (compileInputVal N p (encode M)) = 1 ∧
          expectedCost a (compileInputVal N p (encode M)) ≤ (polyBd k (N + p) : ENNReal) := by
  obtain ⟨a, _, k, _, _, H⟩ := theorem12_log_input_proved 9
  refine ⟨a, k, fun N p hn hp U hu => ?_⟩
  obtain ⟨M, hs, hg, hm⟩ := Algo.X.Bridge.bounded_input p hu
  have hv := encode_val M hg
  have he : (encode M).Near p U := by rwa [DyadicMat.Near, hv]
  have hlen := encode_size M
  obtain ⟨hterm, hcost, _⟩ := H N p (encode M) hn hp (by omega) ⟨U,hu,he⟩
  exact ⟨M,hs,hv,he,hterm,hcost⟩

end Graded.CompileV3.Bridge
