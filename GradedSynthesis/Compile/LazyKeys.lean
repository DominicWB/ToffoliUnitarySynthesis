import GradedSynthesis.Compile.LazyOneRun
import GradedSynthesis.Sec4.LazyKeys

/-!
# The keys of the lazy run at the charged length

`qCost` charges every query of a lazy root attempt at the public code length `keyLen`
(`Compile/LazyOneRun.lean`): `n + 1` bits for the height and `4 (WB + 1)` bits for each of the at
most `Z²` entries of a candidate. **`lz_keys_keyLen`**: on every outcome of positive weight of a
lazy root attempt at a root target of exponent `eR` and width `wR`, the exact codes `keyCode` of
all keys the attempt asked (the keys of its final cache) are pairwise distinct and have length at
most `keyLen`. So the trie keyed by these codes represents the functional cache through every
insertion of the attempt (`Exec.representsOn_insert`), and a lookup or an insertion costs at most
`keyLen + 1` steps, as charged.
-/

namespace Graded.Compile

open Sec4 Sec4.Sched Exact Exec Exec.RT Classical

lemma keyLen_eq (S : Sched) (c : ℝ) (eR wR : ℕ) :
    keyLen S c eR wR = S.n + 1 + 4 * (WB S c eR wR + 1) * Zn S ^ 2 := rfl

/-- **The asked keys have distinct exact codes of the charged length.** -/
theorem lz_keys_keyLen {S : Sched} {c : ℝ} (wt : S.WordTests c) (σf : S.SigmaF) (hS : S.OK)
    (hc : 0 < c) (hc1 : c ≤ 1) (h0 : S.WordsOK σf (S.wc0 σf) c) {eR wR : ℕ}
    {A : Sec5.Mat S.shape S.L} (hA : (S.par c).Adm S.L A) (hA0 : MatRE eR wR A) :
    LAll (S.wordLaw wt σf) ((S.wdata σf c).lawR S.L A) (fun _ => none)
      (fun _ c' => Set.InjOn (S.keyCode c eR wR) {v | c' v ≠ none} ∧
        ∀ v, c' v ≠ none → (S.keyCode c eR wR v).length ≤ keyLen S c eR wR) :=
  lz_keyCodes wt σf hS hc hc1 h0 hA hA0

end Graded.Compile
