import GradedSynthesis.Sec4.LazyRoot
import GradedSynthesis.Exact.Cost
import GradedSynthesis.Exec.Lazy

/-!
# The keys of the lazy root attempt as bit strings

The lazy root attempt (`Sec4/LazyRoot.lean`) asks for the words at a key `⟨k, A + S⟩`: a height
and a candidate, the target `A` of a node at height `k + 1` plus the correction `S` of the trial
(the pilots' corrections included). The cost model charges each query at the public code length
`keyLen` (`Compile/LazyOneRun.lean`). Here every key actually asked gets an exact code of that
length, injective on the keys that can be asked:

* **`HT`** (`Exec.RT`): a Hoare predicate for readers — if every answer read satisfies `Acc`, the
  reader asks only keys of `s` and its results satisfy `P` (on every branch); `HT.bind`,
  `HT.piFin`. **`lall_HT`**: on every lazy outcome of positive weight, every key of the final
  cache was in the initial cache or in `s`, provided every answer of positive weight satisfies
  `Acc`.
* **`lawR_HT`**: for the schedule, with `Acc` = the words are admissible at their candidate, every
  key asked by the sampler's reader at an admissible target of the public sizes `(TE, TW)` lies in
  `GoodK`: height `k < L` and candidate in `ℤ[ζ, 1/2]` at the **public exponent**
  `KE k = max (TE (k + 1)) (Er k)` with width at most `WB` (the parent target from
  `targets_exact`'s rules, the correction from `shiftSeq_mem`'s, aligned and added as in
  `tgtC_mem`); every returned block has the sizes `(Eb, Wb)`.
* **`lz_keys`**: on every outcome of the lazy root attempt every key of the final cache — every
  key the attempt asked — is in `GoodK`.
* **`keyCode`**: `n + 1` bits for the height, then for each of the at most `Z²` entries its four
  coordinates at the public exponent `KE k`, in sign and `WB` bits each. **`keyCode_injOn`**: it is
  injective on `GoodK`; **`keyCode_length_le`**: its length is at most
  `n + 1 + 4 (WB + 1) Z²`, which is `keyLen` (`Compile/LazyKeys.lean`).
* `RepresentsOn`, **`representsOn_insert`**: a trie keyed by an encoding injective on a set of keys
  represents the functional cache on that set, through insertions of keys of the set.

This module belongs to the construction with a cubic amplification step, described in
docs/CUBIC_CONSTRUCTION.md.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace Graded

namespace Exec

/-! ### Tries keyed by an encoding injective on a set -/

/-- The trie represents the functional cache on the keys of `s`. -/
def RepresentsOn {K V : Type} (s : Set K) (enc : K → List Bool) (tr : Trie V)
    (c : K → Option V) : Prop :=
  ∀ k ∈ s, tr.find? (enc k) = c k

lemma representsOn_leaf {K V : Type} (s : Set K) (enc : K → List Bool) :
    RepresentsOn s enc (Trie.leaf : Trie V) (fun _ => none) := fun _ _ => Trie.find?_leaf _

/-- **Insertion in the trie is insertion in the cache**, for an encoding injective on `s` and a
key of `s`. -/
lemma representsOn_insert {K V : Type} [DecidableEq K] {s : Set K} {enc : K → List Bool}
    (henc : Set.InjOn enc s) {tr : Trie V} {c : K → Option V} (h : RepresentsOn s enc tr c)
    {k : K} (hk : k ∈ s) (v : V) :
    RepresentsOn s enc (tr.insert (enc k) v) (Function.update c k (some v)) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; simp [Trie.find?_insert_self]
  · rw [Trie.find?_insert_ne _ _ _ _ (fun e => hjk (henc hk hj e).symm),
      Function.update_of_ne hjk]
    exact h j hj

namespace RT

variable {K : Type} {V : K → Type} {α β : Type}

/-! ### A Hoare predicate for readers -/

/-- **If every answer read satisfies `Acc`, the reader asks only keys of `s` and its results
satisfy `P`**, on every branch. -/
def HT (Acc : ∀ k, V k → Prop) (s : Set K) : RT K V α → (α → Prop) → Prop
  | ret a, P => P a
  | ask k f, P => k ∈ s ∧ ∀ v, Acc k v → HT Acc s (f v) P
  | rand _ f, P => ∀ ω, HT Acc s (f ω) P

variable {Acc : ∀ k, V k → Prop} {s : Set K}

lemma HT.ret' {a : α} {P : α → Prop} (h : P a) : HT Acc s (ret a) P := h

lemma HT.ask' {k : K} {f : V k → RT K V α} {P : α → Prop} (hk : k ∈ s)
    (h : ∀ v, Acc k v → HT Acc s (f v) P) : HT Acc s (ask k f) P := ⟨hk, h⟩

lemma HT.rand' {Ω : Type} [Fintype Ω] {μ : FinLaw Ω} {f : Ω → RT K V α} {P : α → Prop}
    (h : ∀ ω, HT Acc s (f ω) P) : HT Acc s (rand μ f) P := h

lemma HT.mono {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {t : RT K V α}, HT Acc s t P → HT Acc s t Q
  | ret a, h => hPQ a h
  | ask _ f, h => ⟨h.1, fun v hv => HT.mono hPQ (t := f v) (h.2 v hv)⟩
  | rand _ f, h => fun ω => HT.mono hPQ (t := f ω) (h ω)

/-- **Sequencing.** -/
lemma HT.bind {P : α → Prop} {Q : β → Prop} {g : α → RT K V β}
    (hg : ∀ a, P a → HT Acc s (g a) Q) : ∀ {t : RT K V α}, HT Acc s t P → HT Acc s (t.bind g) Q
  | ret a, h => hg a h
  | ask _ f, h => ⟨h.1, fun v hv => HT.bind hg (t := f v) (h.2 v hv)⟩
  | rand _ f, h => fun ω => HT.bind hg (t := f ω) (h ω)

/-- **Sequencing**, with the first reader's triple given first. -/
lemma HT.seq {P : α → Prop} {Q : β → Prop} {t : RT K V α} {g : α → RT K V β}
    (ht : HT Acc s t P) (hg : ∀ a, P a → HT Acc s (g a) Q) : HT Acc s (t.bind g) Q :=
  HT.bind hg ht

/-- **The sequential product.** -/
lemma HT.piFin : ∀ (n : ℕ) {f : Fin n → RT K V β} {P : Fin n → β → Prop},
    (∀ i, HT Acc s (f i) (P i)) → HT Acc s (RT.piFin n f) (fun r => ∀ i, P i (r i))
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, f, P, h => by
    rw [RT.piFin]
    refine HT.seq (h 0) fun b hb => ?_
    refine HT.seq
      (HT.piFin n (f := fun i => f i.succ) (P := fun i => P i.succ) fun i => h i.succ)
      fun r hr => ?_
    refine HT.ret' fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb
    · simpa using hr j

variable [DecidableEq K] [∀ k, Fintype (V k)] (ν : ∀ k, FinLaw (V k))

/-- **The keys of the final cache.** If the reader satisfies `HT Acc s`, every answer of positive
weight satisfies `Acc`, and so does every cached answer, then on every lazy outcome of positive
weight the result satisfies `P` and every key of the final cache was cached before or lies in
`s`. -/
theorem lall_HT (hν : ∀ k v, (ν k).w v ≠ 0 → Acc k v) :
    ∀ (t : RT K V α) (c : Cache K V) {P : α → Prop}, HT Acc s t P →
      (∀ k v, c k = some v → Acc k v) →
      LAll ν t c (fun a c' => P a ∧ ∀ k, c' k ≠ none → c k ≠ none ∨ k ∈ s)
  | ret _, _, _, h, _ => ⟨h, fun _ hk => Or.inl hk⟩
  | ask k f, c, P, h, hc => by
    rcases hck : c k with _ | v
    · simp only [LAll, hck]
      intro v hv
      have hc' : ∀ j w, Function.update c k (some v) j = some w → Acc j w := by
        intro j w hj
        by_cases hjk : j = k
        · subst hjk
          simp only [Function.update_self, Option.some.injEq] at hj
          subst hj
          exact hν _ _ hv
        · rw [Function.update_of_ne hjk] at hj
          exact hc j w hj
      refine LAll.mono ν ?_ (lall_HT hν (f v) _ (h.2 v (hν k v hv)) hc')
      rintro a c' ⟨hP, hK⟩
      refine ⟨hP, fun j hj => ?_⟩
      rcases hK j hj with h1 | h1
      · by_cases hjk : j = k
        · subst hjk; exact Or.inr h.1
        · rw [Function.update_of_ne hjk] at h1; exact Or.inl h1
      · exact Or.inr h1
    · simp only [LAll, hck]
      exact lall_HT hν (f v) c (h.2 v (hc k v hck)) hc
  | rand _ f, c, _, h, hc => fun ω _ => lall_HT hν (f ω) c (h ω) hc

end RT

end Exec

/-! ### Exact codes of integers and of elements of `ℤ[ζ, 1/2]` -/

namespace Exact

/-- The `m` low bits of `n`, least significant first. -/
def natBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, n => (n % 2 == 1) :: natBits m (n / 2)

@[simp] lemma natBits_length : ∀ m n, (natBits m n).length = m
  | 0, _ => rfl
  | m + 1, n => by simp [natBits, natBits_length m]

lemma natBits_inj : ∀ (m : ℕ) {n n' : ℕ}, n < 2 ^ m → n' < 2 ^ m →
    natBits m n = natBits m n' → n = n'
  | 0, n, n', h, h', _ => by simp at h h'; omega
  | m + 1, n, n', h, h', e => by
    simp only [natBits, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    have hd : n / 2 = n' / 2 :=
      natBits_inj m (Nat.div_lt_iff_lt_mul (by norm_num) |>.2 (hp ▸ h))
        (Nat.div_lt_iff_lt_mul (by norm_num) |>.2 (hp ▸ h')) e2
    have hm : n % 2 = n' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one n' with h2 | h2 <;> simp_all
    omega

/-- An integer of absolute value below `2^w`: a sign bit and `w` bits of the absolute value. -/
def intBits (w : ℕ) (a : ℤ) : List Bool := decide (a < 0) :: natBits w a.natAbs

@[simp] lemma intBits_length (w : ℕ) (a : ℤ) : (intBits w a).length = w + 1 := by
  simp [intBits]

lemma natAbs_lt_of_abs_lt {a : ℤ} {w : ℕ} (h : |a| < 2 ^ w) : a.natAbs < 2 ^ w := by
  have : ((a.natAbs : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; push_cast; exact h
  exact_mod_cast this

lemma intBits_inj {w : ℕ} {a a' : ℤ} (h : |a| < 2 ^ w) (h' : |a'| < 2 ^ w)
    (e : intBits w a = intBits w a') : a = a' := by
  simp only [intBits, List.cons.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have hn := natBits_inj w (natAbs_lt_of_abs_lt h) (natAbs_lt_of_abs_lt h') e2
  have hs : (a < 0 ↔ a' < 0) := by simpa using e1
  rcases Int.natAbs_eq_natAbs_iff.1 hn with h1 | h1
  · exact h1
  · subst h1
    by_cases ha : a' < 0
    · exact absurd (hs.2 ha) (by omega)
    · by_cases ha' : -a' < 0
      · exact absurd (hs.1 ha') ha
      · omega

/-- The four coordinates of a representation, `w + 1` bits each. -/
def rqBits (w : ℕ) (x : RQ) : List Bool :=
  intBits w x.a ++ (intBits w x.b ++ (intBits w x.c ++ intBits w x.d))

@[simp] lemma rqBits_length (w : ℕ) (x : RQ) : (rqBits w x).length = 4 * (w + 1) := by
  simp only [rqBits, List.length_append, intBits_length]; ring

lemma rqBits_inj {w : ℕ} {x x' : RQ} (he : x.e = x'.e) (h : x.Fits w) (h' : x'.Fits w)
    (e : rqBits w x = rqBits w x') : x = x' := by
  unfold rqBits at e
  obtain ⟨ea, e⟩ := List.append_inj e (by simp)
  obtain ⟨eb, e⟩ := List.append_inj e (by simp)
  obtain ⟨ec, ed⟩ := List.append_inj e (by simp)
  have ha := intBits_inj h.1 h'.1 ea
  have hb := intBits_inj h.2.1 h'.2.1 eb
  have hc := intBits_inj h.2.2.1 h'.2.2.1 ec
  have hd := intBits_inj h.2.2.2 h'.2.2.2 ed
  cases x; cases x'
  simp_all

/-- **The code of an element of `ℤ[ζ, 1/2]` at the exponent `e`**: the coordinates of its
representation at `e` (unique, `RQ.eq_of_val_eq`); zeros outside the range. -/
noncomputable def entCode (e w : ℕ) (z : ℂ) : List Bool :=
  haveI := Classical.propDecidable (InRE e w z)
  if h : InRE e w z then rqBits w (Classical.choose h) else List.replicate (4 * (w + 1)) false

@[simp] lemma entCode_length (e w : ℕ) (z : ℂ) : (entCode e w z).length = 4 * (w + 1) := by
  unfold entCode; split_ifs <;> simp

lemma entCode_inj {e w : ℕ} {z z' : ℂ} (h : InRE e w z) (h' : InRE e w z')
    (eq : entCode e w z = entCode e w z') : z = z' := by
  unfold entCode at eq
  rw [dif_pos h, dif_pos h'] at eq
  obtain ⟨he, hf, hv⟩ := Classical.choose_spec h
  obtain ⟨he', hf', hv'⟩ := Classical.choose_spec h'
  have := rqBits_inj (he.trans he'.symm) hf hf' eq
  rw [← hv, ← hv', this]

/-! ### Codes of matrices -/

lemma flatten_length_const {γ : Type*} {m : ℕ} :
    ∀ L : List (List γ), (∀ l ∈ L, l.length = m) → L.flatten.length = L.length * m
  | [], _ => by simp
  | l :: L, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (by simp), flatten_length_const L fun l' hl' => h l' (by simp [hl'])]
    ring

lemma flatten_inj_const {γ : Type*} {m : ℕ} :
    ∀ L L' : List (List γ), (∀ l ∈ L, l.length = m) → (∀ l ∈ L', l.length = m) →
      L.length = L'.length → L.flatten = L'.flatten → L = L'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | l :: L, l' :: L', h, h', hl, e => by
    simp only [List.flatten_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by rw [h l (by simp), h' l' (by simp)])
    rw [e1, flatten_inj_const L L' (fun x hx => h x (by simp [hx]))
      (fun x hx => h' x (by simp [hx])) (by simpa using hl) e2]

/-- **The code of a matrix**: the codes of its entries at the exponent `e`, in the order of
`Fintype.equivFin`. -/
noncomputable def matCode {ι : Type*} [Fintype ι] (e w : ℕ) (M : Matrix ι ι ℂ) : List Bool :=
  (List.ofFn fun i : Fin (Fintype.card (ι × ι)) =>
    entCode e w (M ((Fintype.equivFin (ι × ι)).symm i).1
      ((Fintype.equivFin (ι × ι)).symm i).2)).flatten

lemma matCode_length {ι : Type*} [Fintype ι] (e w : ℕ) (M : Matrix ι ι ℂ) :
    (matCode e w M).length = Fintype.card ι ^ 2 * (4 * (w + 1)) := by
  unfold matCode
  rw [flatten_length_const (m := 4 * (w + 1)) _ (fun l hl => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
    exact entCode_length _ _ _)]
  simp [Fintype.card_prod, sq]

lemma matCode_inj {ι : Type*} [Fintype ι] {e w : ℕ} {M M' : Matrix ι ι ℂ} (h : MatRE e w M)
    (h' : MatRE e w M') (eq : matCode e w M = matCode e w M') : M = M' := by
  unfold matCode at eq
  have hL := flatten_inj_const (m := 4 * (w + 1)) _ _
    (fun l hl => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl; exact entCode_length _ _ _)
    (fun l hl => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl; exact entCode_length _ _ _)
    (by simp) eq
  have hf := List.ofFn_injective hL
  ext a b
  have := congrFun hf (Fintype.equivFin (ι × ι) (a, b))
  simp only [Equiv.symm_apply_apply] at this
  exact entCode_inj (h a b) (h' a b) this

end Exact

/-! ### The keys asked by the lazy root attempt -/

namespace Sec4.Sched

open Sec5 Exec Exec.RT Exact Classical

variable (S : Sched)

/-- **The public exponent of the candidates** of the keys of height `k` (the candidates of a node
at height `k + 1`): targets and corrections aligned. -/
noncomputable def KE (c : ℝ) (e₀ : ℕ) (k : ℕ) : ℕ := max (TE S c e₀ (k + 1)) (Er S c k)

/-- **Words admissible at their key**: if the candidate is within `2δ` of an admissible target,
all its child targets are admissible. Every pair of positive weight under `wordLaw` has this
property (`wordLaw_accK`). -/
def AccK (c : ℝ) (σf : S.SigmaF) (v : S.Key) (p : S.BW v.1 × S.BW v.1) : Prop :=
  v.1 < S.L → ∀ A : Mat S.shape (v.1 + 1), (S.par c).Adm (v.1 + 1) A →
    ‖v.2 - A‖ ≤ 2 * S.del c (S.L - (v.1 + 1)) → S.PairOK σf c v.1 v.2 p

/-- **The keys of public size**: height below `L` and candidate over `ℤ[ζ, 1/2]` at the public
exponent `KE` with width at most `WB`. -/
def GoodK (c : ℝ) (e₀ w₀ : ℕ) : Set S.Key :=
  {v | v.1 < S.L ∧ MatRE (KE S c e₀ v.1) (WB S c e₀ w₀) v.2}

lemma mem_GoodK {c : ℝ} {e₀ w₀ : ℕ} {v : S.Key} :
    v ∈ S.GoodK c e₀ w₀ ↔ v.1 < S.L ∧ MatRE (KE S c e₀ v.1) (WB S c e₀ w₀) v.2 := Iff.rfl

variable {S} {c : ℝ}

/-- Every pair of positive weight under the word law is admissible at its key. -/
lemma wordLaw_accK (wt : S.WordTests c) (σf : S.SigmaF) (h0 : S.WordsOK σf (S.wc0 σf) c)
    (v : S.Key) (p : S.BW v.1 × S.BW v.1) (hp : (S.wordLaw wt σf v).w p ≠ 0) :
    S.AccK c σf v p := by
  intro hk A hA hA'
  obtain ⟨x, hx, -⟩ := FinLaw.map_w_ne_zero hp
  rw [← hx]
  unfold proc
  split_ifs with hacc
  · exact S.pairOK_of_accepts wt hk hacc
  · exact h0 v.1 hk A hA v.2 hA'

/-! #### Sizes of the arithmetic of a trial with given words -/

variable {σf : S.SigmaF}

lemma nodeQ_mem {k : ℕ} (hk : k < S.L) (p : S.BW k × S.BW k) {C : Cell S.shape k → Mat S.shape k}
    (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (Eb S c (k + 1)) (Wb S c (k + 1)) ((S.wdata σf c).nodeQ k p C) := by
  have hF : MatRE (EF S c k) (WF S c k) ((S.wdata σf c).F k ((S.wdata σf c).bhatQ k C)) :=
    F_mem (σf := σf) (θ := S.wc0 σf) hk hC
  have h1 := (vwP_mem S σf k p).1.conjTranspose.mul hF
  have h2 := h1.mul (vwP_mem S σf k p).2
  rw [Eb_succ, Wb_succ]
  exact h2

lemma remQ_mem {k : ℕ} (hk : k < S.L) (p : S.BW k × S.BW k) {C : Cell S.shape k → Mat S.shape k}
    (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (Er S c k) (Wr S c k) ((S.wdata σf c).remQ k p C) := by
  have hF : MatRE (EF S c k) (WF S c k) ((S.wdata σf c).F k ((S.wdata σf c).bhatQ k C)) :=
    F_mem (σf := σf) (θ := S.wc0 σf) hk hC
  have hB : MatRE (EB S c k) (Wb S c k + pς S k) ((S.wdata σf c).bhatQ k C) :=
    bhat_mem (σf := σf) (θ := S.wc0 σf) hk hC
  have hD := hF.sub (hB.lift_le (EB_le_EF (S := S) c k))
  have h1 := (vwP_mem S σf k p).1.conjTranspose.mul hD
  have h2 := h1.mul (vwP_mem S σf k p).2
  have h3 : MatRE (Er S c k) (Wr S c k)
      (((S.vwP σf k p).1)ᴴ * ((S.wdata σf c).F k ((S.wdata σf c).bhatQ k C) -
        (S.wdata σf c).bhatQ k C) * (S.vwP σf k p).2) := by
    unfold Er Wr
    rw [Eb_succ]
    exact h2
  exact clp_mem (σf := σf) (θ := S.wc0 σf) k h3

lemma norm_remQ_le (hc : 0 < c) {k : ℕ} (p : S.BW k × S.BW k) (C : Cell S.shape k → Mat S.shape k) :
    ‖(S.wdata σf c).remQ k p C‖ ≤ S.δh c (k + 1) :=
  S.norm_data_clp_le (σf := σf) (θ := S.wc0 σf) hc k _

lemma ctgt_mem {e₀ w₀ k : ℕ} (hk : k < S.L) (p : S.BW k × S.BW k) {A S' : Mat S.shape (k + 1)}
    (hA0 : MatRE (TE S c e₀ (k + 1)) (TW S c e₀ w₀ (k + 1)) A)
    (hS1 : MatRE (Er S c k) (Wr S c k + 1) S') (cc : Cell S.shape k) :
    MatRE (TE S c e₀ k) (TW S c e₀ w₀ k) ((S.wdata σf c).ctgt k (A + S') p cc) := by
  have hA' := hA0.lift_le (le_max_left (TE S c e₀ (k + 1)) (Er S c k))
  have hS'' := hS1.lift_le (le_max_right (TE S c e₀ (k + 1)) (Er S c k))
  have hC := hA'.add hS''
  have hV := (vwP_mem S σf k p).1.mul hC
  have hVW := hV.mul (vwP_mem S σf k p).2.conjTranspose
  have hb := blkOf_mem hVW cc
  have hd := hb.smul_dyadic (qς S k) (pς S k)
  have hς : ((S.ςh (k + 1))⁻¹ : ℝ) = 2 ^ qς S k / 2 ^ pς S k := by
    rw [ςh_dyadic S hk, inv_div]
  have hm0 : MatRE (tgtE (Ev S) (Er S c) (pς S) k (TE S c e₀ (k + 1)))
      (tgtW S.shape (Ev S) (Wv S) (Er S c) (Wr S c) (qς S) k (TE S c e₀ (k + 1))
        (TW S c e₀ w₀ (k + 1)))
      ((((S.ςh (k + 1))⁻¹ : ℝ) : ℂ) •
        blkOf ((S.vwP σf k p).1 * (A + S') * ((S.vwP σf k p).2)ᴴ) cc) := by
    rw [hς]
    exact hd
  have hm : MatRE (tgtE (Ev S) (Er S c) (pς S) k (TE S c e₀ (k + 1)))
      (tgtW S.shape (Ev S) (Wv S) (Er S c) (Wr S c) (qς S) k (TE S c e₀ (k + 1))
        (TW S c e₀ w₀ (k + 1))) ((S.wdata σf c).ctgt k (A + S') p cc) := hm0
  rw [← TE_step c e₀ hk] at hm
  exact hm.mono (TW_step c e₀ w₀ hk)

lemma cand_mem (hS : S.OK) {e₀ w₀ k : ℕ} (hk : k < S.L) {A S' : Mat S.shape (k + 1)}
    (hA0 : MatRE (TE S c e₀ (k + 1)) (TW S c e₀ w₀ (k + 1)) A)
    (hS1 : MatRE (Er S c k) (Wr S c k + 1) S') :
    (⟨k, A + S'⟩ : S.Key) ∈ S.GoodK c e₀ w₀ := by
  refine (mem_GoodK S).2 ⟨hk, ?_⟩
  have hA' := hA0.lift_le (le_max_left (TE S c e₀ (k + 1)) (Er S c k))
  have hS'' := hS1.lift_le (le_max_right (TE S c e₀ (k + 1)) (Er S c k))
  have hsum : MatRE (KE S c e₀ k) _ (A + S') := hA'.add hS''
  refine hsum.mono ?_
  obtain ⟨ht1, ht2⟩ := targets_le hS c e₀ w₀ (k := k + 1) (by omega)
  have h1 := Er_le_Bnd hS c hk
  have h2 := Wr_le_Bnd hS c hk
  have hTB : TB S c e₀ w₀ = e₀ + S.n * dE S c + (w₀ + S.n * dW S c e₀) := rfl
  have hWB : 2 * TB S c e₀ w₀ + 6 * Bnd S c + 2 + Vbar S ≤ WB S c e₀ w₀ := by
    unfold WB; omega
  have hV : 1 ≤ Vbar S := by unfold Vbar; omega
  omega

/-! #### The reader asks only keys of public size -/

variable (σf)

/-- The hypothesis on the reader of the children. -/
abbrev RecOK (c : ℝ) (e₀ w₀ k : ℕ) (rec : Mat S.shape k → (S.wdata σf c).R (Samp S.shape k ×
    Mat S.shape k)) : Prop :=
  ∀ A', (S.par c).Adm k A' → MatRE (TE S c e₀ k) (TW S c e₀ w₀ k) A' →
    HT (S.AccK c σf) (S.GoodK c e₀ w₀) (rec A') (fun x => MatRE (Eb S c k) (Wb S c k) x.2)

variable {σf}

/-- **One trial**: its key has public size, and the blocks of its children have the sizes of
their height. -/
lemma trialR_HT (hS : S.OK) {e₀ w₀ k : ℕ} (hk : k < S.L)
    {rec : Mat S.shape k → (S.wdata σf c).R (Samp S.shape k × Mat S.shape k)}
    (hrec : RecOK σf c e₀ w₀ k rec) {A S' : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA0 : MatRE (TE S c e₀ (k + 1)) (TW S c e₀ w₀ (k + 1)) A)
    (hS1 : MatRE (Er S c k) (Wr S c k + 1) S') (hS2 : ‖S'‖ ≤ 2 * S.del c (S.L - (k + 1))) :
    HT (S.AccK c σf) (S.GoodK c e₀ w₀) ((S.wdata σf c).trialR k rec A S')
      (fun pτ => ∀ cc, MatRE (Eb S c k) (Wb S c k) (pτ.2 cc).2) := by
  unfold WData.trialR
  refine HT.ask' (cand_mem hS hk hA0 hS1) fun p hp => ?_
  have hn : ‖A + S' - A‖ ≤ 2 * S.del c (S.L - (k + 1)) := by rwa [add_sub_cancel_left]
  have hadm : ∀ cc, (S.par c).Adm k ((S.wdata σf c).ctgt k (A + S') p cc) := hp hk A hA hn
  unfold WData.kidsR
  refine HT.seq (P := fun τB => ∀ cc, MatRE (Eb S c k) (Wb S c k) (τB cc).2) ?_
    (fun τB hτB => HT.ret' hτB)
  exact HT.seq (P := fun r => ∀ i, MatRE (Eb S c k) (Wb S c k) (r i).2)
    (HT.piFin _ fun i => hrec _ (hadm _) (ctgt_mem hk p hA0 hS1 _))
    (fun r hr => HT.ret' fun cc => hr _)

/-- **The correction left by a pilot**: sizes `(Er, Wr + 1)` (the multiplier `2` adds a bit) and
norm at most `2δ`. -/
lemma corr_mem (hc : 0 < c) {k : ℕ} (hk : k < S.L) (t : ℕ) (p : S.BW k × S.BW k)
    {C : Cell S.shape k → Mat S.shape k} (hC : ∀ cc, MatRE (Eb S c k) (Wb S c k) (C cc)) :
    MatRE (Er S c k) (Wr S c k + 1)
      (-(((gr (S.shape.H k) t : ℝ) : ℂ) • (S.wdata σf c).remQ k p C)) ∧
    ‖-(((gr (S.shape.H k) t : ℝ) : ℂ) • (S.wdata σf c).remQ k p C)‖ ≤
      2 * S.del c (S.L - (k + 1)) := by
  constructor
  · have h := remQ_mem (σf := σf) hk p hC
    refine MatRE.neg ?_
    unfold gr
    split_ifs
    · have h2 := h.smul_dyadic 1 0
      have e1 : (((2 : ℝ) ^ 1 / 2 ^ 0 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [e1] at h2
      exact h2
    · rw [Complex.ofReal_one, one_smul]
      exact h.mono (Nat.le_succ _)
  · have h := norm_remQ_le (σf := σf) hc p C
    have hδ : S.δh c (k + 1) = S.del c (S.L - (k + 1)) :=
      S.data_δ (σf := σf) (θ := S.wc0 σf) (by omega) (by omega)
    rw [hδ] at h
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gr_pos _ t)]
    exact mul_le_mul (gr_le_two _ t) h (norm_nonneg _) (by norm_num)

/-- **The pilots**: the correction after `t` pilots has the sizes `(Er, Wr + 1)` and norm at most
`2δ`. -/
lemma chainR_HT (hS : S.OK) (hc : 0 < c) {e₀ w₀ k : ℕ} (hk : k < S.L)
    {rec : Mat S.shape k → (S.wdata σf c).R (Samp S.shape k × Mat S.shape k)}
    (hrec : RecOK σf c e₀ w₀ k rec) {A : Mat S.shape (k + 1)} (hA : (S.par c).Adm (k + 1) A)
    (hA0 : MatRE (TE S c e₀ (k + 1)) (TW S c e₀ w₀ (k + 1)) A) :
    ∀ t, HT (S.AccK c σf) (S.GoodK c e₀ w₀) ((S.wdata σf c).chainR k rec A t)
      (fun πS => MatRE (Er S c k) (Wr S c k + 1) πS.2 ∧
        ‖πS.2‖ ≤ 2 * S.del c (S.L - (k + 1)))
  | 0 => by
    have hδ := S.data_δ_pos (σf := σf) (θ := S.wc0 σf) hc (k + 1)
    rw [S.data_δ (by omega) (by omega)] at hδ
    have h0 : ‖(0 : Mat S.shape (k + 1))‖ ≤ 2 * S.del c (S.L - (k + 1)) := by
      rw [norm_zero]; linarith
    rw [WData.chainR]
    exact HT.ret' ⟨MatRE.zero, h0⟩
  | t + 1 => by
    rw [WData.chainR]
    refine HT.seq (chainR_HT hS hc hk hrec hA hA0 t) fun πS hπS => ?_
    exact HT.seq (trialR_HT hS hk hrec hA hA0 hπS.1 hπS.2)
      fun pτ hpτ => HT.ret' (corr_mem hc hk t pτ.1 hpτ)

/-- **The sampler's reader asks only keys of public size**: at an admissible target of the public
sizes of its height, every key asked (when every answer read is admissible at its key) lies in
`GoodK`, and the returned block has the sizes `(Eb, Wb)`. -/
theorem lawR_HT (hS : S.OK) (hc : 0 < c) (hc1 : c ≤ 1) (e₀ w₀ : ℕ) :
    ∀ k, k ≤ S.L → RecOK σf c e₀ w₀ k ((S.wdata σf c).lawR k)
  | 0, _, A, hA, _ => by
    rw [WData.lawR]
    refine HT.rand' fun ω => HT.ret' ?_
    have h1 : ‖A‖ ≤ 1 := hA.1.trans ((amp_le_c hS hc _ (by omega)).trans hc1)
    exact rnd_mem S (fun a a' => Sec3.norm_entry_le_one h1 a a') ω
  | k + 1, hk, A, hA, hA0 => by
    have hrec := lawR_HT hS hc hc1 e₀ w₀ k (by omega)
    rw [WData.lawR]
    refine HT.rand' fun K => ?_
    refine HT.seq (chainR_HT hS hc (by omega) hrec hA hA0 K) fun πS hπS => ?_
    exact HT.seq (trialR_HT hS (by omega) hrec hA hA0 hπS.1 hπS.2)
      fun pτ hpτ => HT.ret' (nodeQ_mem (by omega) pτ.1 hpτ)

/-- **Every key asked by the lazy root attempt has public size**: for a root target of exponent
`e₀` and width `w₀`, on every outcome of positive weight every key of the final cache (every key
the attempt asked, since it starts from the empty cache) lies in `GoodK`. -/
theorem lz_keys (wt : S.WordTests c) (σf : S.SigmaF) (hS : S.OK) (hc : 0 < c) (hc1 : c ≤ 1)
    (h0 : S.WordsOK σf (S.wc0 σf) c) {e₀ w₀ : ℕ} {A : Mat S.shape S.L}
    (hA : (S.par c).Adm S.L A) (hA0 : MatRE e₀ w₀ A) :
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
      (fun _ c' => ∀ v, c' v ≠ none → v ∈ S.GoodK c e₀ w₀) := by
  have hA1 : MatRE (TE S c e₀ S.L) (TW S c e₀ w₀ S.L) A := by
    unfold TE TW
    rw [Nat.sub_self]
    exact hA0
  have h := lall_HT (S.wordLaw wt σf) (wordLaw_accK wt σf h0) _ (fun _ => none)
    (lawR_HT hS hc hc1 e₀ w₀ S.L le_rfl A hA hA1) (fun _ _ h => by cases h)
  refine LAll.mono _ (fun _ c' hc' v hv => ?_) h
  rcases hc'.2 v hv with h1 | h1
  · exact absurd rfl h1
  · exact h1

/-! ### The codes of the keys -/

variable (S)

/-- **The code of a key**: `n + 1` bits for the height, then the matrix code of the candidate at
the public exponent `KE` of its height and the width `WB`. -/
noncomputable def keyCode (c : ℝ) (e₀ w₀ : ℕ) (v : S.Key) : List Bool :=
  natBits (S.n + 1) v.1 ++ matCode (KE S c e₀ v.1) (WB S c e₀ w₀) v.2

variable {S}

/-- **The codes are injective on the keys of public size.** -/
theorem keyCode_injOn (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) :
    Set.InjOn (S.keyCode c e₀ w₀) (S.GoodK c e₀ w₀) := by
  rintro ⟨k, M⟩ ⟨hk, hM⟩ ⟨k', M'⟩ ⟨hk', hM'⟩ e
  have hk1 : k < S.L := hk
  have hk1' : k' < S.L := hk'
  unfold keyCode at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have hL := S.L_le_n hS
  have hn : S.n < 2 ^ (S.n + 1) :=
    (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hkk : k = k' := natBits_inj (S.n + 1) (n := k) (n' := k') (by omega) (by omega) e1
  subst hkk
  have hMM : M = M' := matCode_inj (M := M) (M' := M') hM hM' e2
  subst hMM
  rfl

/-- **The length of a code** is at most `n + 1 + 4 (WB + 1) Z²` (`keyLen`). -/
theorem keyCode_length_le (hS : S.OK) (c : ℝ) (e₀ w₀ : ℕ) {v : S.Key}
    (hv : v ∈ S.GoodK c e₀ w₀) :
    (S.keyCode c e₀ w₀ v).length ≤ S.n + 1 + 4 * (WB S c e₀ w₀ + 1) * Zn S ^ 2 := by
  unfold keyCode
  rw [List.length_append, natBits_length, matCode_length]
  have hz := zdim_le hS (k := v.1 + 1) (by have := hv.1; omega)
  have hz' : Fintype.card (Ix S.shape (v.1 + 1)) ≤ Zn S := by
    have : zdim S (v.1 + 1) = Fintype.card (Ix S.shape (v.1 + 1)) := rfl
    omega
  have h2 : Fintype.card (Ix S.shape (v.1 + 1)) ^ 2 ≤ Zn S ^ 2 := Nat.pow_le_pow_left hz' 2
  have h3 := Nat.mul_le_mul_right (4 * (WB S c e₀ w₀ + 1)) h2
  calc S.n + 1 + Fintype.card (Ix S.shape (v.1 + 1)) ^ 2 * (4 * (WB S c e₀ w₀ + 1))
      ≤ S.n + 1 + Zn S ^ 2 * (4 * (WB S c e₀ w₀ + 1)) := by omega
    _ = S.n + 1 + 4 * (WB S c e₀ w₀ + 1) * Zn S ^ 2 := by ring

/-- **The keys of the lazy root attempt as bit strings**: on every outcome of positive weight, the
codes of the keys of the final cache are pairwise distinct and of length at most
`n + 1 + 4 (WB + 1) Z²`; so a trie keyed by the codes represents the cache through all insertions
of the attempt (`representsOn_insert`). -/
theorem lz_keyCodes (wt : S.WordTests c) (σf : S.SigmaF) (hS : S.OK) (hc : 0 < c) (hc1 : c ≤ 1)
    (h0 : S.WordsOK σf (S.wc0 σf) c) {e₀ w₀ : ℕ} {A : Mat S.shape S.L}
    (hA : (S.par c).Adm S.L A) (hA0 : MatRE e₀ w₀ A) :
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
      (fun _ c' => Set.InjOn (S.keyCode c e₀ w₀) {v | c' v ≠ none} ∧
        ∀ v, c' v ≠ none →
          (S.keyCode c e₀ w₀ v).length ≤ S.n + 1 + 4 * (WB S c e₀ w₀ + 1) * Zn S ^ 2) :=
  LAll.mono _ (fun _ c' h => ⟨by
      intro a ha b hb e
      exact keyCode_injOn hS c e₀ w₀ (h a ha) (h b hb) e,
    fun v hv => keyCode_length_le hS c e₀ w₀ (h v hv)⟩)
    (lz_keys wt σf hS hc hc1 h0 hA hA0)

end Sec4.Sched

end Graded
