import GradedSynthesis.Gen.InvBase
import GradedSynthesis.Gen.LvlSup
import GradedSynthesis.Gen.LvlNode
import GradedSynthesis.Gen.LvlMode

/-!
# The description of the node wrapper, the basis words and the mode of an invocation (Sections 4.4,
7.2)

The node wrapper of an invocation (`Level.NodeLay.nodeC`, Eq. (69)) runs the selector Hadamards,
the first basis word, the grade step, the timestamped product of the time slots, the grade step,
the second basis word, the signs and flag flip of the selector branches and the selector
Hadamards. The basis words are word circuits (`Level.WordLay.wordG`, Lemma 5.2) around a seed
loader, the read of a seed table under the external label (Eq. (222), `Ext.extRead`). An
invocation runs its body in the mode of its direction and enable (`Level.modeC`): the enable
gates, the body, the enable gates again.

* `wordR`, **`wordR_val`**: the description of a basis word, from the counted loader;
* `nodeR`, **`nodeR_val`**: the description of the node wrapper around counted descriptions of
  the two words and of the core;
* `modeR`, **`modeR_val`**: the description of an invocation in its mode;
* the conditions `Prg.FeedOK` and `Prg.WireBound` of these descriptions.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Gen

namespace InvG

open Exec Graded.Level

/-! ### The basis words -/

/-- **The counted basis word** (`WordLay.wordG`): the word circuit of word `i` on the placement
of the families `μN`, `sdN`, `datN`, `scN`, the enable `weN`, around the counted loader `ldR`. -/
def wordR (u β t : ℕ) (μN sdN datN scN : ℕ → Cnt ℕ) (weN : Cnt ℕ) (i : ℕ)
    (ldR : Cnt (List (Gate ℕ))) : Cnt (Prg CRule ℕ) := do
  let ld ← ldR
  let we ← weN
  let l ← Gen.Level.WordLay.wordGR u β t μN sdN datN scN we i ld
  pure (.gates l)

section Word

variable {ι : Type} [DecidableEq ι] {u β t : ℕ} (f : ι → ℕ) (L : WordLay ι u β t)
  (hq : u + β ≠ 0) (i : Fin 2) (ld : List (Gate ι)) (μN sdN datN scN : ℕ → Cnt ℕ) (weN : Cnt ℕ)
  (ldR : Cnt (List (Gate ℕ)))
  (hμ : ∀ k : Fin 2, (μN k).val = f (L.μ k))
  (hsd : ∀ k : Fin (Walsh.WG.rW u β t), (sdN k).val = f (L.sd k))
  (hdat : ∀ v : Fin u ⊕ Fin β, (datN (Rk.rk v)).val = f (L.dat v))
  (hsc : ∀ v : Walsh.WG.Sw u β t, (scN (Rk.rk v)).val = f (L.sc v))
  (hwe : weN.val = f L.we) (hld : ldR.val = ld.map (Gate.map f))
include hμ hsd hdat hsc hwe hld

lemma wordR_val_eq :
    (wordR u β t μN sdN datN scN weN i ldR).val = .gates ((L.wordG hq i ld).map (Gate.map f)) := by
  simp only [wordR, val_bind, val_pure, hld, hwe]
  rw [Gen.Level.WordLay.wordGR_val f L hq i ld μN sdN datN scN hμ hsd hdat hsc]

/-- **The counted basis word expands to the word circuit relabelled.** -/
theorem wordR_val :
    Prg.circ CRule.sem (wordR u β t μN sdN datN scN weN i ldR).val =
      (Circ.ofList (L.wordG hq i ld)).map f := by
  rw [wordR_val_eq f L hq i ld μN sdN datN scN weN ldR hμ hsd hdat hsc hwe hld, circ_gates_map]

include hq in
lemma wireBound_wordR {B : ℕ} (hf : ∀ v, f v < B) :
    Prg.WireBound B (wordR u β t μN sdN datN scN weN i ldR).val := by
  rw [wordR_val_eq f L hq i ld μN sdN datN scN weN ldR hμ hsd hdat hsc hwe hld]
  exact wireBound_gates_map f hf _

end Word

lemma feedOK_wordR (u β t : ℕ) (μN sdN datN scN : ℕ → Cnt ℕ) (weN : Cnt ℕ) (i : ℕ)
    (ldR : Cnt (List (Gate ℕ))) : Prg.FeedOK (wordR u β t μN sdN datN scN weN i ldR).val := by
  simp only [wordR, val_bind, val_pure]
  trivial

/-! ### The node wrapper -/

/-- **The counted node wrapper** (`NodeLay.nodeC`): the selector Hadamards, the first word `w1`,
the grade step, the core, the grade step, the second word `w2`, the signs and flag flip and the
selector Hadamards; the node's wires numbered by `q4N` on the ranks of `NW4`, the direction and
the enable by `waN`, `weN`, the ancillas by `anSN`, `anGN`. -/
def nodeR (h j nCW : ℕ) (q4N : ℕ → Cnt ℕ) (waN weN : Cnt ℕ) (anSN anGN : ℕ → Cnt ℕ)
    (w1 core w2 : Cnt (Prg CRule ℕ)) : Cnt (Prg CRule ℕ) := do
  let wa ← waN
  let we ← weN
  let hs ← Gen.Level.NodeLay.hSelR q4N
  let a ← w1
  let gp ← Gen.Level.NodeLay.gPreGR h j nCW q4N wa we anGN
  let cr ← core
  let gq ← Gen.Level.NodeLay.gPostGR h j nCW q4N wa we anGN
  let b ← w2
  let sf ← Gen.Level.NodeLay.sfLR q4N we anSN
  let tl ← appendC sf hs
  pure (.seq (.gates hs) (.seq a (.seq (.gates gp) (.seq cr (.seq (.gates gq)
    (.seq b (.gates tl)))))))

section Node

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h j : ℕ} {CW CD : Type} [Rk CW] [Rk CD]
  (f : ι → ℕ) (L : NodeLay h j CW CD ι) (q4N : ℕ → Cnt ℕ) (waN weN : Cnt ℕ)
  (anSN anGN : ℕ → Cnt ℕ) (w1 core w2 : Cnt (Prg CRule ℕ))
  (hq : ∀ v, (q4N (Rk.rk v)).val = f (L.q4 v)) (hwa : waN.val = f L.wa) (hwe : weN.val = f L.we)
  (haS : ∀ i : Fin 5, (anSN i).val = f (L.anS i)) (haG : ∀ i : Fin 2, (anGN i).val = f (L.anG i))
include hq hwa hwe haS haG

lemma nodeR_val_eq :
    (nodeR h j (Rk.card CW) q4N waN weN anSN anGN w1 core w2).val =
      .seq (.gates (L.hSel.map (Gate.map f))) (.seq w1.val (.seq (.gates (L.gPreG.map (Gate.map f)))
        (.seq core.val (.seq (.gates (L.gPostG.map (Gate.map f))) (.seq w2.val
          (.gates ((L.sfL ++ L.hSel).map (Gate.map f)))))))) := by
  have e1 := Gen.Level.NodeLay.hSelR_val f L q4N hq
  have e2 := Gen.Level.NodeLay.gPreGR_val f L q4N anGN hq haG
  have e3 := Gen.Level.NodeLay.gPostGR_val f L q4N anGN hq haG
  have e4 := Gen.Level.NodeLay.sfLR_val f L q4N anSN hq haS
  simp only [nodeR, val_bind, val_pure, appendC_val, hwa, hwe, e1, e2, e3, e4, List.map_append]

/-- **The counted node wrapper expands to the node wrapper relabelled**, around descriptions of
the two words and of the core that expand to them relabelled. -/
theorem nodeR_val (c₁ cc c₂ : Circ ι) (h1 : Prg.circ CRule.sem w1.val = c₁.map f)
    (hc : Prg.circ CRule.sem core.val = cc.map f) (h2 : Prg.circ CRule.sem w2.val = c₂.map f) :
    Prg.circ CRule.sem (nodeR h j (Rk.card CW) q4N waN weN anSN anGN w1 core w2).val =
      (L.nodeC cc c₁ c₂).map f := by
  rw [nodeR_val_eq f L q4N waN weN anSN anGN w1 core w2 hq hwa hwe haS haG]
  simp only [circ_seq, circ_gates_map, h1, hc, h2, NodeLay.nodeC, Circ.map_seq]

lemma feedOK_nodeR (h1 : Prg.FeedOK w1.val) (hc : Prg.FeedOK core.val)
    (h2 : Prg.FeedOK w2.val) :
    Prg.FeedOK (nodeR h j (Rk.card CW) q4N waN weN anSN anGN w1 core w2).val := by
  rw [nodeR_val_eq f L q4N waN weN anSN anGN w1 core w2 hq hwa hwe haS haG]
  exact ⟨trivial, h1, trivial, hc, trivial, h2, trivial⟩

lemma wireBound_nodeR {B : ℕ} (hf : ∀ v, f v < B) (h1 : Prg.WireBound B w1.val)
    (hc : Prg.WireBound B core.val) (h2 : Prg.WireBound B w2.val) :
    Prg.WireBound B (nodeR h j (Rk.card CW) q4N waN weN anSN anGN w1 core w2).val := by
  rw [nodeR_val_eq f L q4N waN weN anSN anGN w1 core w2 hq hwa hwe haS haG]
  exact ⟨wireBound_gates_map f hf _, h1, wireBound_gates_map f hf _, hc,
    wireBound_gates_map f hf _, h2, wireBound_gates_map f hf _⟩

end Node

/-! ### The mode of an invocation -/

/-- **The counted invocation in its mode** (`Level.modeC`): the enable gates (CNOTs from the mode
wires `mdN 0`, `mdN 1` into the enable `enN`), the body, the enable gates again. -/
def modeR (mdN : ℕ → Cnt ℕ) (enN : Cnt ℕ) (body : Cnt (Prg CRule ℕ)) : Cnt (Prg CRule ℕ) := do
  let en ← enN
  let l ← Gen.Level.enGR mdN en
  let b ← body
  pure (.seq (.gates l) (.seq b (.gates l)))

section Mode

variable {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (md : Fin 2 → ι) (en : ι)
  (mdN : ℕ → Cnt ℕ) (enN : Cnt ℕ) (body : Cnt (Prg CRule ℕ))
  (hmd : ∀ i : Fin 2, (mdN i).val = f (md i)) (hen : enN.val = f en)
include hmd hen

lemma modeR_val_eq :
    (modeR mdN enN body).val = .seq (.gates ((Level.enG md en).map (Gate.map f)))
      (.seq body.val (.gates ((Level.enG md en).map (Gate.map f)))) := by
  simp only [modeR, val_bind, val_pure, hen, Gen.Level.enGR_val f md en mdN hmd]

/-- **The counted invocation in its mode expands to `modeC` relabelled.** -/
theorem modeR_val (c : Circ ι) (hb : Prg.circ CRule.sem body.val = c.map f) :
    Prg.circ CRule.sem (modeR mdN enN body).val = (Level.modeC md en c).map f := by
  rw [modeR_val_eq f md en mdN enN body hmd hen]
  simp only [circ_seq, circ_gates_map, hb, Level.modeC, Circ.map_seq]

lemma feedOK_modeR (hb : Prg.FeedOK body.val) : Prg.FeedOK (modeR mdN enN body).val := by
  rw [modeR_val_eq f md en mdN enN body hmd hen]
  exact ⟨trivial, hb, trivial⟩

lemma wireBound_modeR {B : ℕ} (hf : ∀ v, f v < B) (hb : Prg.WireBound B body.val) :
    Prg.WireBound B (modeR mdN enN body).val := by
  rw [modeR_val_eq f md en mdN enN body hmd hen]
  exact ⟨wireBound_gates_map f hf _, hb, wireBound_gates_map f hf _⟩

end Mode

end InvG

end Gen

end Graded
