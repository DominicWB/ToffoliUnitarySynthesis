import GradedSynthesis.Gen.InvCostI

/-!
# Rank families computed from a counted parameter (Theorem 2.2)

The counted rank functions of an invocation (`InvG.IRk`) are given for a parameter (the sizes of
the invocation) that is itself computed by a counted computation. `IRk.pre c g` runs `c` before
every evaluation and then the family `g` at its value:

* `IRk.pre_ok`: if `g c.val` computes the ranks (`IRk.OK`), so does `IRk.pre c g`;
* `IRk.pre_cost`: if the evaluations of `g c.val` cost at most `cR` (`IRk.Cost`), those of
  `IRk.pre c g` cost at most `c.cost + cR`.
-/

namespace Graded

namespace Gen

open Exec Graded.Level Graded.Round Graded.Depth

namespace InvG

/-- **The rank families of `g a`, each evaluation preceded by the counted parameter `a ← c`.** -/
def IRk.pre {α : Type} (c : Cnt α) (g : α → IRk) : IRk where
  md i := do let a ← c; (g a).md i
  en := do let a ← c; (g a).en
  yi i := do let a ← c; (g a).yi i
  iR i := do let a ← c; (g a).iR i
  e i := do let a ← c; (g a).e i
  g i := do let a ← c; (g a).g i
  reg i := do let a ← c; (g a).reg i
  pks i := do let a ← c; (g a).pks i
  r i := do let a ← c; (g a).r i
  gB i := do let a ← c; (g a).gB i
  eB i := do let a ← c; (g a).eB i
  iG i := do let a ← c; (g a).iG i
  iC i := do let a ← c; (g a).iC i
  wd i := do let a ← c; (g a).wd i
  ax := do let a ← c; (g a).ax
  tg i := do let a ← c; (g a).tg i
  tg0 := do let a ← c; (g a).tg0
  q4 i := do let a ← c; (g a).q4 i
  anS i := do let a ← c; (g a).anS i
  anG i := do let a ← c; (g a).anG i
  wmu i := do let a ← c; (g a).wmu i
  wsd i := do let a ← c; (g a).wsd i
  wsc i := do let a ← c; (g a).wsc i
  dat i := do let a ← c; (g a).dat i
  swd i := do let a ← c; (g a).swd i
  sax := do let a ← c; (g a).sax
  ts i := do let a ← c; (g a).ts i
  chPl i x := do let a ← c; (g a).chPl i x
  roV i := do let a ← c; (g a).roV i

section Pre

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l)
  (Lr Lc Li : ℕ) (Scc : Type) [Rk Scc]

/-- **The prefixed families compute the ranks** when the families at the parameter's value do. -/
theorem IRk.pre_ok {α : Type} (c : Cnt α) (g : α → IRk)
    (hg : (g c.val).OK P hl h hh Lr Lc Li Scc) : (IRk.pre c g).OK P hl h hh Lr Lc Li Scc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := hg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩

/-- **The prefixed families cost the parameter more** per evaluation. -/
theorem IRk.pre_cost {α : Type} (c : Cnt α) (g : α → IRk) {cR : ℕ}
    (hg : (g c.val).Cost P h Lr Lc Li Scc cR) :
    (IRk.pre c g).Cost P h Lr Lc Li Scc (c.cost + cR) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hg
  exact ⟨fun i => Nat.add_le_add_left (h1 i) _,
    Nat.add_le_add_left h2 _,
    fun i => Nat.add_le_add_left (h3 i) _,
    fun i => Nat.add_le_add_left (h4 i) _,
    fun i => Nat.add_le_add_left (h5 i) _,
    fun i => Nat.add_le_add_left (h6 i) _,
    fun i => Nat.add_le_add_left (h7 i) _,
    fun i => Nat.add_le_add_left (h8 i) _,
    fun i => Nat.add_le_add_left (h9 i) _,
    fun i => Nat.add_le_add_left (h10 i) _,
    fun i => Nat.add_le_add_left (h11 i) _,
    fun i => Nat.add_le_add_left (h12 i) _,
    fun i => Nat.add_le_add_left (h13 i) _,
    fun i => Nat.add_le_add_left (h14 i) _,
    Nat.add_le_add_left h15 _,
    fun i => Nat.add_le_add_left (h16 i) _,
    Nat.add_le_add_left h17 _,
    fun i => Nat.add_le_add_left (h18 i) _,
    fun i => Nat.add_le_add_left (h19 i) _,
    fun i => Nat.add_le_add_left (h20 i) _,
    fun i => Nat.add_le_add_left (h21 i) _,
    fun i => Nat.add_le_add_left (h22 i) _,
    fun i => Nat.add_le_add_left (h23 i) _,
    fun i => Nat.add_le_add_left (h24 i) _,
    fun i => Nat.add_le_add_left (h25 i) _,
    Nat.add_le_add_left h26 _,
    fun i => Nat.add_le_add_left (h27 i) _,
    fun i x => Nat.add_le_add_left (h28 i x) _⟩

end Pre

end InvG

end Gen

end Graded
