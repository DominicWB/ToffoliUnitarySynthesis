import GradedSynthesis.Closures.OnlineBridge.Causal

/-!
# All classical computation during one execution of a circuit

Theorem 2.2 states that for every sequence of measurement outcomes the total classical computation
during one execution of the circuit takes polynomial time. We prove this on the finite bit machine
with two deterministic programs that run at every operation that depends on measurement outcomes:

* `storeProg` appends the outcomes of the current measurement to the list of all earlier outcomes;
* `stepProg` reads the description of the circuit and this list, and writes the gates of the
  current correction.

The input of `stepProg` contains no later outcomes. The program calculates the number of outcomes of
each later measurement from the description, completes the record with zeros, calls
`evalFullRecordProg` and selects the current correction. All these steps are charged.

* `Gen.loop`: a loop that ends when a bit of its state is zero;
* `Gen.widths`: write the number of outcomes of every measurement in a description;
* `bitCost`, `callCost`: the cost of one call, with reading the input and writing the output;
* `Controls`: what the two programs guarantee for a circuit;
* `controls_of_length`: the guarantees for every circuit, with a bound that is polynomial in the
  length of its description.
-/

set_option synthInstance.maxSize 1024

namespace Graded.CompileV3

open BitWhile

universe u

/-! ### A loop that ends when a bit of its state is zero -/

/-- The context of one round of a loop. The input is the current state. -/
def loopCtx (Γ : GenCtx.{u}) (n : Γ.X → ℕ) (s : Γ.X → ℕ → Val)
    (hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x)) : GenCtx.{u} where
  X := Gen.ScanArg Γ n
  size z := Γ.size z.x
  input z := s z.x z.i
  ge z := Γ.ge z.x
  small := hs.imp fun _ h z => h z.x z.i z.hi.le

/-- Iterate `step` from `s x 0` to `s x (n x)`. The program does not know the number `n x` of
rounds: the first entry of the state `s x i` is one for `i < n x` and zero for `i = n x`. -/
def Gen.loop {Γ : GenCtx.{u}} (n : Γ.X → ℕ) (s : Γ.X → ℕ → Val) (hn : Small Γ n)
    (hs : ∃ k, ∀ x i, i ≤ n x → (s x i).bitLen ≤ polyBd k (Γ.size x))
    (hflag : ∀ x i, i ≤ n x → ∃ v, s x i = valOfPair (valOfBool (decide (i < n x))) v)
    (init : Gen Γ fun x => s x 0) (step : Gen (loopCtx Γ n s hs) fun z => s z.x (z.i + 1)) :
    Gen Γ fun x => s x (n x) :=
  ofSmallSpec (callProg init.prog 0 1 2 ;;
    .while (.get (.var 1) (.const 0)) (callProg step.prog 1 1 2)) (by
    obtain ⟨ki, hki⟩ := init.spec_exists
    obtain ⟨kt, hkt⟩ := step.spec_exists
    obtain ⟨ks, hks⟩ := hs
    let S : Γ.X → ℕ := fun x => polyBd ks (Γ.size x)
    let B : Γ.X → ℕ := fun x => 2 + S x + polyBd kt (Γ.size x) + S x
    let C : Γ.X → ℕ := fun x => 2 * S x + 4
    have hS : Small Γ S := ⟨ks, fun _ => le_rfl⟩
    have hC : Small Γ C := Small.add (Small.of_le_mul 2 hS fun _ => le_rfl) (Small.const 4)
    have hB : Small Γ B := Small.add (Small.add (Small.add (Small.const 2) hS)
      ⟨kt, fun _ => le_rfl⟩) hS
    refine ⟨fun x => 1 + (2 + (Γ.input x).bitLen + polyBd ki (Γ.size x) + (s x 0).bitLen) +
      (n x * (C x + B x) + C x), Small.add (Small.add (Small.const 1) (Small.add (Small.add
        (Small.add (Small.const 2) Γ.small) ⟨ki, fun _ => le_rfl⟩) init.small))
          (Small.add (Small.mul hn (Small.add hC hB)) hC), fun x => ?_⟩
    let Inv : (ℕ → Val) → Prop := fun env => ∃ i ≤ n x, env 1 = s x i
    let V : (ℕ → Val) → ℕ := fun env => sInf {j | ∃ i ≤ n x, env 1 = s x i ∧ j = n x - i}
    have hcond : ∀ env i, i ≤ n x → env 1 = s x i →
        (evalExpr env (.get (.var 1) (.const 0))).1.toBool = decide (i < n x) ∧
        (evalExpr env (.get (.var 1) (.const 0))).2 ≤ C x := by
      intro env i hi h1
      have hb := hks x i hi
      obtain ⟨v, hv⟩ := hflag x i hi
      constructor
      · by_cases h : i < n x <;> simp [evalExpr, h1, hv, valOfPair, valOfBool, h]
      · rw [hv] at hb
        simp only [bitLen_valOfPair] at hb
        simp [evalExpr, h1, hv, C, S, valOfPair]
        omega
    have hbody : DetSpec (callProg step.prog 1 1 2)
        (fun env => Inv env ∧ (evalExpr env (.get (.var 1) (.const 0))).1.toBool = true)
        (fun env env' => Inv env' ∧ V env' < V env) (fun _ => B x) := by
      rintro env ⟨⟨i₀, hi₀, h₀⟩, ht⟩
      obtain ⟨i, hi, h1, hV⟩ : V env ∈ {j | ∃ i ≤ n x, env 1 = s x i ∧ j = n x - i} :=
        Nat.sInf_mem ⟨_, i₀, hi₀, h₀, rfl⟩
      have hlt : i < n x := by
        rw [(hcond env i hi h1).1] at ht
        exact of_decide_eq_true ht
      obtain ⟨m, hd, ho, hf, hc⟩ := callProg_spec (hkt ⟨x, i, hlt⟩) 1 1 2 env h1
      refine ⟨m, hd, ⟨⟨i + 1, hlt, ho.1⟩, ?_⟩, hf, hc.trans ?_⟩
      · have h2 : V (stepDet^[m] ⟨env, [callProg step.prog 1 1 2], 0⟩).env ≤ n x - (i + 1) :=
          Nat.sInf_le ⟨i + 1, hlt, ho.1, rfl⟩
        omega
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (hks x i hi) _) _)
          (hks x (i + 1) hlt)
    have hloop := detSpec_while_uniform (.get (.var 1) (.const 0)) (callProg step.prog 1 1 2)
      Inv V (fun _ => B x) (C x + B x) (C x) hbody
      (fun env ⟨i, hi, h⟩ _ => Nat.add_le_add_right (hcond env i hi h).2 _)
      (fun env ⟨i, hi, h⟩ _ => (hcond env i hi h).2)
    have hV : ∀ env, Inv env → V env ≤ n x := by
      rintro env ⟨i, hi, h⟩
      have h' : V env ≤ n x - i := Nat.sInf_le ⟨i, hi, h, rfl⟩
      exact h'.trans (Nat.sub_le _ _)
    refine detSpec_seq_const (callProg_spec (hki x) 0 1 2)
      (detSpec_weaken hloop (fun _ h => h) (fun _ _ _ h _ => h) (fun env h =>
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (hV env h)) _))
      (fun _ _ _ h _ => ⟨0, Nat.zero_le _, h.1⟩) ?_
    rintro _ _ env _ _ ⟨⟨i, hi, h1⟩, hf⟩ _ _
    rw [(hcond env i hi h1).1] at hf
    have : i = n x := le_antisymm hi (not_lt.1 (of_decide_eq_false hf))
    rw [h1, this])

/-! ### The parts of a circuit description -/

namespace CircuitDesc

variable {ι : Type*}

/-- The number of nested compositions in a description. -/
def depth : CircuitDesc ι → ℕ
  | .seq a b => max a.depth b.depth + 1
  | _ => 0

/-- The number of qubits in each measured register. -/
def regs : CircuitDesc ι → ℕ
  | .feed m _ _ _ => m
  | .tele m _ _ _ _ => m
  | _ => 0

/-- Replace compositions by the list of their two parts, `i` times. -/
def parts : ℕ → CircuitDesc ι → List (CircuitDesc ι)
  | i + 1, .seq a b => a.parts i ++ b.parts i
  | _, D => [D]

lemma parts_zero (D : CircuitDesc ι) : D.parts 0 = [D] := by cases D <;> rfl

lemma parts_succ (D : CircuitDesc ι) (i : ℕ) :
    D.parts (i + 1) = (D.parts i).flatMap (parts 1) := by
  induction D generalizing i with
  | seq a b ha hb =>
    cases i with
    | zero => simp [parts]
    | succ i => rw [parts, ha, hb, parts, List.flatMap_append]
  | _ => cases i <;> simp [parts]

lemma flatMap_siteWidths_parts (D : CircuitDesc ι) (i : ℕ) :
    (D.parts i).flatMap siteWidths = D.siteWidths := by
  induction D generalizing i with
  | seq a b ha hb => cases i <;> simp [parts, siteWidths, ha, hb]
  | _ => cases i <;> simp [parts]

lemma depth_of_mem_parts (D : CircuitDesc ι) {i : ℕ} (h : D.depth ≤ i) :
    ∀ E ∈ D.parts i, E.depth = 0 := by
  induction D generalizing i with
  | seq a b ha hb =>
    cases i with
    | zero => simp [depth] at h
    | succ i =>
      simp only [depth, Nat.add_le_add_iff_right, max_le_iff] at h
      intro E hE
      rcases List.mem_append.1 hE with hE | hE
      · exact ha h.1 E hE
      · exact hb h.2 E hE
  | _ => cases i <;> simp [parts, depth]

lemma length_parts_le (D : CircuitDesc ι) (i : ℕ) :
    (D.parts i).length ≤ (D.parts (i + 1)).length := by
  induction D generalizing i with
  | seq a b ha hb =>
    cases i with
    | zero => simp [parts]
    | succ i =>
      simp only [parts, List.length_append]
      exact Nat.add_le_add (ha i) (hb i)
  | _ => cases i <;> simp [parts]

/-- The number of parts increases exactly until no compositions are left. -/
lemma length_parts_lt_iff (D : CircuitDesc ι) (i : ℕ) :
    (D.parts i).length < (D.parts (i + 1)).length ↔ i < D.depth := by
  induction D generalizing i with
  | seq a b ha hb =>
    cases i with
    | zero => simp [parts, depth]
    | succ i =>
      have h1 := ha i
      have h2 := hb i
      have h3 := a.length_parts_le i
      have h4 := b.length_parts_le i
      have h5 : i + 1 < depth (.seq a b) ↔ i < a.depth ∨ i < b.depth := by simp [depth]
      rw [h5, ← h1, ← h2]
      simp only [parts, List.length_append]
      omega
  | _ => cases i <;> simp [parts, depth]

lemma depth_le_treeSize (D : CircuitDesc ι) : D.depth ≤ D.treeSize := by
  induction D with
  | seq a b ha hb => simp only [depth, treeSize]; omega
  | _ => simp [depth]

lemma sum_bitLen_parts_le (w : ι → ℕ) (D : CircuitDesc ι) (i : ℕ) :
    ((D.parts i).map fun E => 1 + (descValOf w E).bitLen).sum ≤ 1 + (descValOf w D).bitLen := by
  induction D generalizing i with
  | seq a b ha hb =>
    cases i with
    | zero => simp [parts]
    | succ i =>
      have h1 := ha i
      have h2 := hb i
      rw [bitLen_descValOf_seq]
      simp only [parts, List.map_append, List.sum_append]
      omega
  | _ => cases i <;> simp [parts]

end CircuitDesc

/-! ### Writing the number of outcomes of every measurement -/

/-- The entries of an array. -/
def items : Val → List Val
  | .arr xs => xs
  | .int _ => []

lemma arr_items_descValOf {ι : Type*} (w : ι → ℕ) (D : CircuitDesc ι) :
    descValOf w D = .arr (items (descValOf w D)) := by cases D <;> rfl

namespace Gen

variable {Γ : GenCtx.{u}} {ι : Γ.X → Type*} {w : ∀ x, ι x → ℕ}

/-- Write entry `i` of a description. -/
def entry {D : ∀ x, CircuitDesc (ι x)} (g : Gen Γ fun x => descValOf (w x) (D x)) (i : ℕ) :
    Gen Γ fun x => (items (descValOf (w x) (D x))).getD i (.int 0) :=
  getArrD (congr g fun _ => arr_items_descValOf _ _) (constNat i)

/-- Entry `i` of a list of descriptions. -/
def part {L : ∀ x, List (CircuitDesc (ι x))}
    (g : Gen Γ fun x => valOfList (descValOf (w x)) (L x)) (hn : Small Γ fun x => (L x).length) :
    Gen (finArgCtx Γ (fun x => (L x).length) hn)
      fun z => descValOf (w z.x) ((L z.x)[z.i]'z.hi) :=
  congr (getArr (Γ := finArgCtx Γ (fun x => (L x).length) hn)
    (xs := fun z => (L z.x).map (descValOf (w z.x))) (liftFin g) finIdx
    fun z => by simpa using z.hi) fun z => by simp

/-- Write a list of values for every description in a list. -/
def flatMapParts {L : ∀ x, List (CircuitDesc (ι x))} (f : ∀ x, CircuitDesc (ι x) → List Val)
    (g : Gen Γ fun x => valOfList (descValOf (w x)) (L x)) (hn : Small Γ fun x => (L x).length)
    (gf : Gen (finArgCtx Γ (fun x => (L x).length) hn)
      fun z => .arr (f z.x ((L z.x)[z.i]'z.hi))) :
    Gen Γ fun x => .arr ((L x).flatMap (f x)) :=
  congr (flatMapArr _ (fun x (i : Fin (L x).length) => f x (L x)[i.1])
    (congr (lenArr g) fun _ => by simp) hn gf) fun x => by
      have h : L x = (List.finRange (L x).length).map fun i => (L x)[i.1] :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      congr 1
      conv_rhs => rw [h, List.flatMap_map]

/-- Replace every composition in a list of descriptions by its two parts. -/
def expand {L : ∀ x, List (CircuitDesc (ι x))}
    (g : Gen Γ fun x => valOfList (descValOf (w x)) (L x)) :
    Gen Γ fun x => valOfList (descValOf (w x)) ((L x).flatMap (CircuitDesc.parts 1)) :=
  have hn : Small Γ fun x => (L x).length :=
    Small.mono (Small.length_of_arr g.small) fun _ => by simp
  congr (flatMapParts (fun x D => (D.parts 1).map (descValOf (w x))) g hn
    (congr (ite (eqVal (entry (part g hn) 0) (constInt 3))
      (arr2 (entry (part g hn) 1) (entry (part g hn) 2)) (arr1 (part g hn))) fun z => by
        cases (L z.x)[z.i]'z.hi <;>
          simp [items, descValOf, CircuitDesc.parts, valOfInt]))
    fun x => by rw [valOfList, List.map_flatMap]

/-- Write the state of the loop that splits a description: whether compositions are left, and the
current list of parts. -/
def splitState {L : ∀ x, List (CircuitDesc (ι x))}
    (g : Gen Γ fun x => valOfList (descValOf (w x)) (L x)) :
    Gen Γ fun x => valOfPair
      (valOfBool (decide ((L x).length < ((L x).flatMap (CircuitDesc.parts 1)).length)))
      (valOfList (descValOf (w x)) (L x)) :=
  pair (ltNat (congr (lenArr g) fun _ => by simp) (congr (lenArr (expand g)) fun _ => by simp)) g

/-- Split a description into its parts without compositions. -/
def split {D : ∀ x, CircuitDesc (ι x)} (g : Gen Γ fun x => descValOf (w x) (D x)) :
    Gen Γ fun x => valOfList (descValOf (w x)) ((D x).parts (D x).depth) :=
  have hb : ∃ k, ∀ x i, i ≤ (D x).depth → (valOfPair (valOfBool (decide (i < (D x).depth)))
      (valOfList (descValOf (w x)) ((D x).parts i))).bitLen ≤ polyBd k (Γ.size x) := by
    obtain ⟨k, hk⟩ := Small.add g.small (Small.const 8)
    refine ⟨k, fun x i _ => le_trans ?_ (show (descValOf (w x) (D x)).bitLen + 8 ≤ _ from hk x)⟩
    have h1 := bitLen_valOfBool_le (decide (i < (D x).depth))
    have h2 := (D x).sum_bitLen_parts_le (w x) i
    rw [bitLen_valOfPair, bitLen_valOfList]
    omega
  have hst (x) (i) : valOfPair (valOfBool (decide (((D x).parts i).length <
      (((D x).parts i).flatMap (CircuitDesc.parts 1)).length)))
        (valOfList (descValOf (w x)) ((D x).parts i)) =
      valOfPair (valOfBool (decide (i < (D x).depth)))
        (valOfList (descValOf (w x)) ((D x).parts i)) := by
    rw [← CircuitDesc.parts_succ]
    simp only [CircuitDesc.length_parts_lt_iff]
  snd (loop (fun x => (D x).depth) (fun x i => valOfPair (valOfBool (decide (i < (D x).depth)))
      (valOfList (descValOf (w x)) ((D x).parts i)))
    (Small.mono g.small fun x =>
      (D x).depth_le_treeSize.trans (treeSize_le_bitLen_descValOf (w x) (D x)))
    hb (fun _ _ _ => ⟨_, rfl⟩)
    (congr (splitState (L := fun x => (D x).parts 0) (congr (arr1 g) fun x => by
      rw [CircuitDesc.parts_zero]; rfl)) fun x => hst x 0)
    (congr (splitState (Γ := loopCtx Γ _ _ hb) (w := fun z => w z.x)
      (L := fun z => (D z.x).parts (z.i + 1)) (congr (expand (Γ := loopCtx Γ _ _ hb)
      (w := fun z => w z.x) (L := fun z => (D z.x).parts z.i) (snd Gen.id)) fun z => by
        rw [CircuitDesc.parts_succ])) fun z => hst z.x (z.i + 1)))

/-- Write the number of outcomes of every measurement in a description. -/
def widths {D : ∀ x, CircuitDesc (ι x)} (g : Gen Γ fun x => descValOf (w x) (D x)) :
    Gen Γ fun x => valOfList valOfNat (D x).siteWidths :=
  have hn : Small Γ fun x => ((D x).parts (D x).depth).length :=
    Small.mono (Small.length_of_arr (split g).small) fun _ => by simp
  let e := part (split g) hn
  have he (z : (finArgCtx Γ _ hn).X) :
      (((D z.x).parts (D z.x).depth)[z.i]'z.hi).depth = 0 :=
    (D z.x).depth_of_mem_parts le_rfl _ (List.getElem_mem _)
  let gm : Gen (finArgCtx Γ _ hn) fun z =>
      valOfNat (((D z.x).parts (D z.x).depth)[z.i]'z.hi).regs :=
    congr (ite (eqVal (entry e 0) (constInt 0)) (constNat 0) (entry e 1)) fun z => by
      have h := he z
      revert h
      cases ((D z.x).parts (D z.x).depth)[z.i]'z.hi <;>
        simp [items, descValOf, CircuitDesc.regs, CircuitDesc.depth, valOfInt]
  congr (flatMapParts (fun _ D => D.siteWidths.map valOfNat) (split g) hn
    (congr (ite (eqVal (entry e 0) (constInt 1)) (arr1 gm)
      (ite (eqVal (entry e 0) (constInt 2)) (arr1 (mulNat (constNat 2) gm)) emptyArr)) fun z => by
        have h := he z
        revert h
        cases ((D z.x).parts (D z.x).depth)[z.i]'z.hi <;>
          simp [items, descValOf, CircuitDesc.regs, CircuitDesc.depth, valOfInt,
            CircuitDesc.siteWidths])) fun x => by
    rw [← List.map_flatMap, CircuitDesc.flatMap_siteWidths_parts, valOfList]

end Gen

/-! ### The cost of one call -/

/-- The number of bit operations of `P` on the input `v`, from the start until it halts. It is zero
if `P` does not halt, which `Runs` excludes. -/
noncomputable def bitCost (P : DetProg) (v : Val) : ℕ := by
  classical
  exact if h : ∃ n, (stepDet^[n] (initCfg P v)).done then
    (stepDet^[Nat.find h] (initCfg P v)).cost else 0

/-- `bitCost` is the exact number of bit operations of a run, not only an upper bound. -/
theorem bitCost_eq {P : DetProg} {v : Val} {n : ℕ}
    (h : (stepDet^[n] (initCfg P v)).done) :
    bitCost P v = (stepDet^[n] (initCfg P v)).cost := by
  classical
  have hex : ∃ n, (stepDet^[n] (initCfg P v)).done := ⟨n, h⟩
  have hfix : ∀ c : Cfg false, c.done → ∀ m, stepDet^[m] c = c := by
    intro c hc m
    refine Function.iterate_fixed ?_ m
    unfold Cfg.done at hc
    simp [stepDet, hc]
  rw [bitCost, dif_pos hex]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.find_min' hex h)
  rw [hm, Function.iterate_add_apply, hfix _ (Nat.find_spec hex)]

/-- **The cost of one call** of `P` that reads `v` and writes `out`: the length of the input, all
bit operations of the program and the length of the output. -/
noncomputable def callCost (P : DetProg) (v out : Val) : ℕ := v.bitLen + bitCost P v + out.bitLen

lemma callCost_le {P : DetProg} {v out : Val} {B : ℕ} (h : Runs P v out B) :
    callCost P v out ≤ 2 * v.bitLen + 3 * B := by
  have h1 := h.bitLen_out_le_tight
  obtain ⟨n, hd, -, hc⟩ := h
  have h2 := bitCost_eq hd
  unfold callCost
  omega

namespace Bridge

/-! ### The two programs that run during the execution of the circuit -/

/-- The list of the outcomes of the first `n` measurements. -/
def seen {ι : Type*} {D : CircuitDesc ι} (fr : FullRecord D) (n : ℕ) : Val :=
  valOfHist (fr.hist.take n)

/-- The outcomes of measurement `i`. -/
def outcome {ι : Type*} {D : CircuitDesc ι} (fr : FullRecord D) (i : Fin D.numSites) : List Bool :=
  fr.hist[i.1]'(by rw [fr.length_hist]; exact i.2)

/-- The correction after measurement `i`. -/
def correction {ι : Type*} [DecidableEq ι] {D : CircuitDesc ι} (fr : FullRecord D)
    (i : Fin D.numSites) : List (Gate ι) :=
  fr.allActions[i.1]'(by rw [fr.length_allActions]; exact i.2)

/-- A circuit, a measurement record and the number of the current measurement. -/
structure Call where
  /-- The dimension of the target. -/
  N : ℕ
  /-- The description of the circuit. -/
  d : CompilerOutput N
  /-- The outcomes of all measurements. -/
  fr : FullRecord d.desc
  /-- The number of the current measurement. -/
  i : Fin d.desc.numSites

namespace Call

/-- The input of `storeProg`: the earlier outcomes and the current outcomes. -/
def storeInput (x : Call) : Val :=
  valOfPair (seen x.fr x.i) (valOfBitList (outcome x.fr x.i))

/-- The input of `stepProg`: the description and the outcomes seen so far. -/
def stepInput (x : Call) : Val := valOfPair (outputVal x.d) (seen x.fr (x.i + 1))

/-- The size of a call is the length of the description. -/
def size (x : Call) : ℕ := (outputVal x.d).bitLen

lemma size_ge (x : Call) : 4 ≤ x.size :=
  (bitLen_descValOf_pos _ x.d.desc).trans (bitLen_descVal_le_outputVal x.d)

lemma bitLen_hist_le (x : Call) : (valOfHist x.fr.hist).bitLen ≤ 4 * x.size :=
  (bitLen_valOfHist_le _ x.fr).trans (Nat.mul_le_mul_left 4 (bitLen_descVal_le_outputVal x.d))

lemma bitLen_seen_le (x : Call) (n : ℕ) : (seen x.fr n).bitLen ≤ 4 * x.size := by
  refine le_trans ?_ x.bitLen_hist_le
  rw [seen, valOfHist, valOfList, List.map_take]
  exact Gen.Val.bitLen_arr_take_le _ n

lemma lt_length (x : Call) : x.i.1 < x.fr.hist.length := by rw [x.fr.length_hist]; exact x.i.2

lemma bitLen_mem_hist_le (x : Call) {bs : List Bool} (h : bs ∈ x.fr.hist) :
    (valOfBitList bs).bitLen ≤ 4 * x.size := by
  refine le_trans ?_ x.bitLen_hist_le
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
    (f := fun bs => 1 + (valOfBitList bs).bitLen) h)
  rw [valOfHist, bitLen_valOfList]
  omega

lemma width_le (x : Call) {m : ℕ} (h : m ∈ x.d.desc.siteWidths) : m ≤ 4 * x.size := by
  rw [← x.fr.valid] at h
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 h
  have h1 := Val.two_mul_length_add_one_le_bitLen (bs.map valOfBool)
  have h2 : (Val.arr (bs.map valOfBool)).bitLen ≤ 4 * x.size := x.bitLen_mem_hist_le hbs
  rw [List.length_map] at h1
  omega

/-- The calls of `storeProg`. -/
def storeCtx : GenCtx.{0} where
  X := Call
  size := size
  input := storeInput
  ge x := by have := x.size_ge; omega
  small := ⟨4, fun x => by
    have h1 := x.bitLen_seen_le x.i
    have h2 := x.bitLen_mem_hist_le (List.getElem_mem x.lt_length)
    have h3 := x.size_ge
    simp only [storeInput, bitLen_valOfPair, outcome, polyBd]
    nlinarith [Nat.pow_le_pow_right (show 1 ≤ x.size + 2 by omega) (show 2 ≤ 4 by omega)]⟩

/-- The calls of `stepProg`. -/
def stepCtx : GenCtx.{0} where
  X := Call
  size := size
  input := stepInput
  ge x := by have := x.size_ge; omega
  small := ⟨4, fun x => by
    have h1 := x.bitLen_seen_le (x.i + 1)
    have h3 := x.size_ge
    have h4 : (outputVal x.d).bitLen = x.size := rfl
    simp only [stepInput, bitLen_valOfPair, polyBd, h4]
    nlinarith [Nat.pow_le_pow_right (show 1 ≤ x.size + 2 by omega) (show 2 ≤ 4 by omega)]⟩

/-- Append the current outcomes to the list. -/
def genStore : Gen storeCtx fun x => seen x.fr (x.i + 1) :=
  Gen.congr (Gen.pushArr (Γ := storeCtx) (xs := fun x => (x.fr.hist.take x.i).map valOfBitList)
    (Gen.fst Gen.id) (Gen.snd Gen.id)) fun x => by
      rw [seen, valOfHist, valOfList, List.take_succ_eq_append_getElem x.lt_length, List.map_append]
      rfl

/-- The outcomes seen so far. -/
def genSeen : Gen stepCtx fun x => .arr ((x.fr.hist.take (x.i + 1)).map valOfBitList) :=
  Gen.snd (Γ := stepCtx) Gen.id

/-- The number of outcomes of every measurement in the circuit. -/
def genWidths : Gen stepCtx fun x => .arr (x.d.desc.siteWidths.map valOfNat) :=
  Gen.widths (w := fun _ v => (wireIdx v).1) (Gen.congr (Gen.getArrD (Γ := stepCtx)
    (xs := fun x => [valOfNat x.d.n, valOfNat x.d.A_sz, valOfNat x.d.T_sz, descVal x.d.desc])
    (Gen.fst Gen.id) (Gen.constNat 3)) fun _ => rfl)

/-- The number of measurements after the current one. -/
def later (x : Call) : ℕ := x.d.desc.siteWidths.length - (x.i + 1)

lemma small_later : Small stepCtx later :=
  Small.mono (Small.length_of_arr genWidths.small) fun x => by
    simp only [later, List.length_map]; omega

/-- The number of outcomes of a later measurement. -/
def laterWidth (z : (Gen.finArgCtx stepCtx later small_later).X) : ℕ :=
  z.x.d.desc.siteWidths[z.x.i + 1 + z.i]'(by have := z.hi; unfold later at this; omega)

lemma small_laterWidth : Small (Gen.finArgCtx stepCtx later small_later) laterWidth :=
  Small.of_le_mul 4 Small.size fun z => z.x.width_le (List.getElem_mem _)

/-- The number of outcomes seen so far. -/
def genCount : Gen stepCtx fun x => valOfNat (x.i + 1) :=
  Gen.congr (Gen.lenArr genSeen) fun x => by
    have := x.lt_length
    rw [List.length_map, List.length_take, min_eq_left (by omega)]

/-- Zeros for the outcomes of a later measurement. -/
def genZeros : Gen (Gen.finArgCtx stepCtx later small_later) fun z =>
    valOfBitList (List.replicate (laterWidth z) false) :=
  Gen.congr (Gen.tabulate laterWidth (fun _ _ => valOfBool false)
    (Gen.congr (Gen.getArr (Γ := Gen.finArgCtx stepCtx later small_later)
      (xs := fun z => z.x.d.desc.siteWidths.map valOfNat) (Gen.liftFin genWidths)
      (Gen.addNat (Gen.liftFin genCount) Gen.finIdx) fun z => by
        have := z.hi; unfold later at this; rw [List.length_map]; omega) fun z => by
          simp [laterWidth]) small_laterWidth (Gen.constBool false)) fun z => by
    simp [valOfFinVec, valOfList, valOfBitList]

/-- The full record that is completed with zeros. -/
def genPadded : Gen stepCtx fun x => valOfHist (padded x.fr (x.i + 1)).hist :=
  Gen.congr (Gen.appendArr genSeen (Gen.tabulate later
    (fun (x : Call) j => valOfBitList (List.replicate
      (x.d.desc.siteWidths[x.i.1 + 1 + j.1]'(by have := j.2; unfold later at this; omega)) false))
    (Gen.congr (Gen.subNat (Gen.lenArr genWidths) genCount) fun x => by
      rw [later, List.length_map]) small_later genZeros)) fun x => by
    simp only [padded, valOfHist, valOfList, List.map_append]
    congr 2
    refine List.ext_getElem ?_ fun _ _ _ => ?_
    · simp [later]
    · simp

lemma small_eval : Small stepCtx fun x => polyBd k_eval x.size := ⟨k_eval, fun _ => le_rfl⟩

/-- All corrections for the completed record. -/
def genEval : Gen stepCtx fun x => .arr ((padded x.fr (x.i + 1)).allActions.map gateListVal) :=
  Gen.ofRunsProg (Γ := stepCtx) evalFullRecordProg (fun x => polyBd k_eval x.size)
    (Gen.pair (Gen.fst (Γ := stepCtx) Gen.id) genPadded) small_eval
    fun x => evalFullRecordProg_spec x.d (padded x.fr (x.i + 1))

/-- The current correction. -/
def genStep : Gen stepCtx fun x => gateListVal (correction x.fr x.i) :=
  Gen.congr (Gen.getArr genEval (Gen.congr (Gen.subNat genCount (Gen.constNat 1)) fun x => by
    rw [Nat.add_sub_cancel]) fun x => by
      rw [List.length_map, FullRecord.length_allActions]; exact x.i.2) fun x => by
    have h := padded_prefix x.fr (x.i + 1) x.i.2
    have hi : x.i.1 < (padded x.fr (x.i + 1)).allActions.length := by
      rw [FullRecord.length_allActions]; exact x.i.2
    rw [List.getElem_map]
    congr 1
    have e := congrArg (fun l => l[x.i.1]?) h
    simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _)] at e
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by
      rw [FullRecord.length_allActions]; exact x.i.2)] at e
    exact Option.some.inj e

end Call

/-- **The program that stores the outcomes.** It reads the list of all earlier outcomes and the
outcomes of the current measurement, and writes the list with the current outcomes appended. -/
def storeProg : DetProg := Call.genStore.prog

/-- **The program that computes one correction.** It reads the description of the circuit and the
list of all outcomes up to the current measurement, and writes the gates of the current
correction. -/
def stepProg : DetProg := Call.genStep.prog

/-! ### The total classical computation -/

section Total

variable {N : ℕ} {d : CompilerOutput N}

/-- **The total classical computation during one execution of the circuit.** For every measurement
`i`, `store` appends the outcomes to the list and `step` computes the correction. We sum over all
measurements the bit operations of both programs, together with the lengths of their inputs and
outputs. -/
noncomputable def executionCost (store step : DetProg) (fr : FullRecord d.desc) : ℕ :=
  ∑ i : Fin d.desc.numSites,
    (callCost store (valOfPair (seen fr i) (valOfBitList (outcome fr i))) (seen fr (i + 1)) +
      callCost step (valOfPair (outputVal d) (seen fr (i + 1))) (gateListVal (correction fr i)))

/-- **The guarantees during execution.** The programs `store` and `step` compute the correction
after every measurement from the description of the circuit and the outcomes seen so far, for every
sequence of outcomes, and the whole computation takes at most `R` bit operations. -/
structure Controls (store step : DetProg) (d : CompilerOutput N) (R : ℕ) : Prop where
  /-- After measurement `i`, `store` appends its outcomes to the list of all earlier outcomes. -/
  stores : ∀ (fr : FullRecord d.desc) (i : Fin d.desc.numSites),
    Runs store (valOfPair (seen fr i) (valOfBitList (outcome fr i))) (seen fr (i + 1)) R
  /-- From the description and this list, `step` writes exactly the gates of correction `i`. -/
  corrects : ∀ (fr : FullRecord d.desc) (i : Fin d.desc.numSites),
    Runs step (valOfPair (outputVal d) (seen fr (i + 1))) (gateListVal (correction fr i)) R
  /-- The total classical computation takes at most `R` bit operations. -/
  total : ∀ fr : FullRecord d.desc, executionCost store step fr ≤ R

/-- The guarantees hold for larger bounds. -/
lemma Controls.mono {store step : DetProg} {R R' : ℕ} (h : Controls store step d R) (hR : R ≤ R') :
    Controls store step d R' :=
  ⟨fun fr i => (h.stores fr i).mono hR, fun fr i => (h.corrects fr i).mono hR,
    fun fr => (h.total fr).trans hR⟩

end Total

/-- **The total classical computation is polynomial for every circuit.** The bound is one polynomial
in the length of the description. It holds for every circuit description, every dimension and every
sequence of measurement outcomes. -/
theorem controls : ∃ κ : ℕ, ∀ (N : ℕ) (d : CompilerOutput N),
    Controls storeProg stepProg d (polyBd κ (outputVal d).bitLen) := by
  let a := Call.genStore.k
  let b := Call.genStep.k
  have hp (j : ℕ) : Small Call.stepCtx fun x => polyBd j x.size := ⟨j, fun _ => le_rfl⟩
  have hs : Small Call.stepCtx fun x => 2 * x.storeInput.bitLen + 3 * polyBd a x.size :=
    Small.add (Small.of_le_mul 2 Call.storeCtx.small fun _ => le_rfl)
      (Small.of_le_mul 3 (hp a) fun _ => le_rfl)
  have ht : Small Call.stepCtx fun x => 2 * x.stepInput.bitLen + 3 * polyBd b x.size :=
    Small.add (Small.of_le_mul 2 Call.stepCtx.small fun _ => le_rfl)
      (Small.of_le_mul 3 (hp b) fun _ => le_rfl)
  obtain ⟨κ, hκ⟩ := Small.add hs ht
  have hκ' (x : Call) : 2 * x.storeInput.bitLen + 3 * polyBd a x.size +
      (2 * x.stepInput.bitLen + 3 * polyBd b x.size) ≤ polyBd κ x.size := hκ x
  have h1 (x : Call) : Runs storeProg x.storeInput (seen x.fr (x.i + 1)) (polyBd a x.size) :=
    Call.genStore.runs x
  have h2 (x : Call) : Runs stepProg x.stepInput (gateListVal (correction x.fr x.i))
      (polyBd b x.size) := Call.genStep.runs x
  refine ⟨κ + 1, fun N d => ?_⟩
  have hm : polyBd κ (outputVal d).bitLen ≤ polyBd (κ + 1) (outputVal d).bitLen :=
    polyBd_mono_left (Nat.le_succ κ)
  refine ⟨fun fr i => (h1 ⟨N, d, fr, i⟩).mono (le_trans ?_ hm),
    fun fr i => (h2 ⟨N, d, fr, i⟩).mono (le_trans ?_ hm), fun fr => ?_⟩
  · have := hκ' ⟨N, d, fr, i⟩
    simp only [Call.size] at this ⊢
    omega
  · have := hκ' ⟨N, d, fr, i⟩
    simp only [Call.size] at this ⊢
    omega
  · have hi (i : Fin d.desc.numSites) := (Nat.add_le_add (callCost_le (h1 ⟨N, d, fr, i⟩))
      (callCost_le (h2 ⟨N, d, fr, i⟩))).trans (hκ' ⟨N, d, fr, i⟩)
    have hn : d.desc.numSites ≤ (outputVal d).bitLen + 2 :=
      ((numSites_le_bitLen_descValOf _ d.desc).trans (bitLen_descVal_le_outputVal d)).trans
        (Nat.le_add_right _ 2)
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    change ∑ _i : Fin d.desc.numSites, polyBd κ (outputVal d).bitLen ≤ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    simp only [polyBd, pow_succ]
    ring

/-- **The guarantees for a circuit whose description has polynomial length.** If the description has
at most `(n + 2) ^ k` bits, the total classical computation takes at most
`(n + 2) ^ (κ (k + 1))` bit operations, where `κ` does not depend on the circuit, `k` or `n`. -/
theorem controls_of_length : ∃ κ : ℕ, ∀ (k n N : ℕ) (d : CompilerOutput N), 2 ≤ n →
    (outputVal d).bitLen ≤ polyBd k n →
      Controls storeProg stepProg d (polyBd (κ * (k + 1)) n) := by
  obtain ⟨κ, h⟩ := controls
  exact ⟨κ, fun k n N d hn hd => (h N d).mono
    ((polyBd_mono_right hd).trans (polyBd_comp_le hn κ k))⟩

end Bridge

end Graded.CompileV3
