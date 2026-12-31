import GradedSynthesis.Level.IWord

/-!
# The resources of the word circuits of an invocation

* `Walsh.WG.tof_fullW`, `Walsh.WG.tofCount_fullW`: the coherent circuit of the word (A4) has
  exactly `4 + (8t + 1) · 8t (u + β)²` Toffoli gates: four in the enables and, in each of the
  `8t + 1` steps, four Horner evaluations of `2t` multiply-add steps with `(u + β)²` Toffoli gates
  each (`Walsh.tof_evL`).
* `tofCount_wordI`: a word circuit of an invocation at height `h + 1` has exactly the
  `2 · 2^{L_c} r` Toffoli gates of its two seed loads (`r = rS l h` seed bits,
  `Ext.tofCount_extRead`) and those of the coherent circuit at `t = tW l`,
  `u + β = uB l h + bB l h`;
  `tofCount_wordI_le`, `tofCount_wordI_le'`: at most `2 · 2^{L_c} r + 273 n⁴` and at most
  `136 · 2^{L_c} n³ + 273 n⁴`, `n = l + 1`.
* `opCount_wordI`: the two seed loads, the two copies of the enable and the coherent circuit;
  `opCount_wordI_le`: with the bound of the reads uniform in the table (`Ext.length_extRead_le`)
  and the operation count `Walsh.WG.opW` of the coherent circuit (`Walsh.WG.length_fullW`);
  `opCount_wordI_le'`: with `opW ≤ 1366 n⁴`; `opCount_wordI_le_logb`: with the asymptotic bound
  of the linear maps of the reads (Eq. (228)).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 65536

namespace Graded

namespace Walsh

namespace WG

variable (u β t : ℕ) (hq : u + β ≠ 0)

/-- The Hadamard layer has no Toffoli gates. -/
lemma tof_hReg {ι : Type*} {m : ℕ} (r : Fin m → ι) : ((Circ.hReg r).map Gate.tof).sum = 0 := by
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hn
  obtain ⟨i, rfl⟩ := mem_hReg hg
  rfl

/-- The Toffoli gates of an alternating gate list with Toffoli-free separators. -/
lemma tof_zigC {ι : Type*} (hs : List (Gate ι)) (h0 : (hs.map Gate.tof).sum = 0) :
    ∀ gs : List (List (Gate ι)),
      ((zigC hs gs).map Gate.tof).sum = (gs.map fun g => (g.map Gate.tof).sum).sum
  | [] => by simp [zigC]
  | [g] => by simp [zigC]
  | g :: g' :: l => by
    have ih := tof_zigC hs h0 (g' :: l)
    simp only [zigC, List.map_append, List.sum_append, h0, ih, List.map_cons, List.sum_cons,
      zero_add]

/-- The Toffoli gates of one step: four Horner evaluations of `2t (u + β)²` each. -/
lemma tof_stepW (i : Fin (8 * t + 1)) :
    ((stepW u β t hq i).map Gate.tof).sum = 8 * t * ((u + β) * (u + β)) := by
  simp only [stepW, sgW, evW, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    tof_evL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Gate.tof]
  ring

/-- **The Toffoli count of the coherent circuit of the word (A4)**: `4 + (8t + 1) · 8t (u + β)²`. -/
lemma tof_fullW :
    ((fullW u β t hq).map Gate.tof).sum = 4 + (8 * t + 1) * (8 * t * ((u + β) * (u + β))) := by
  have hb : ((bodyW u β t hq).map Gate.tof).sum = (8 * t + 1) * (8 * t * ((u + β) * (u + β))) := by
    rw [bodyW, tof_zigC _ (tof_hReg _), List.map_map]
    have e : ((fun g : List (Gate (Ww u β t)) => (g.map Gate.tof).sum) ∘ stepW u β t hq) =
        fun _ => 8 * t * ((u + β) * (u + β)) := funext fun i => tof_stepW u β t hq i
    rw [e, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  simp only [fullW, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, hb, encW,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
  ring

/-- **The Toffoli count of the coherent circuit of the word (A4)** as a circuit. -/
lemma tofCount_fullW :
    (Circ.ofList (fullW u β t hq)).tofCount = 4 + (8 * t + 1) * (8 * t * ((u + β) * (u + β))) := by
  rw [Circ.tofCount_ofList, tof_fullW]

end WG

end Walsh

end Graded

namespace Graded

namespace Level

open Prog Round Depth Supply Bank Colour

section Counts

variable {l : ℕ} (P : Plan l) (hl : 4095 ≤ l) (h : ℕ) (hh : h ≤ kk l) (Lr Lc Li : ℕ) (Scc : Type)
  [Fintype Scc] [DecidableEq Scc]

/-- The Toffoli gates of a seed load: `2^{L_c} r` for the `r = rS l h` seed bits. -/
lemma tof_ldI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    ((ldI P hl h Lr Lc Li Scc desc i).map Gate.tof).sum = 2 ^ Lc * rS l h := by
  rw [← Circ.tofCount_ofList]
  exact Ext.tofCount_extRead _ _ _ _ _ _

/-- **The Toffoli count of a word circuit of an invocation**: the `2^{L_c} r` Toffoli gates of each
of its two seed loads and the `4 + (8t + 1) · 8t (u + β)²` of the coherent circuit of the word
(A4) (`Walsh.WG.tofCount_fullW`), with `r = rS l h`, `t = tW l`, `u = uB l h`, `β = bB l h`. -/
theorem tofCount_wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).tofCount =
      2 * (2 ^ Lc * rS l h) +
        (4 + (8 * tW l + 1) * (8 * tW l * ((uB l h + bB l h) * (uB l h + bB l h)))) := by
  have hm : ∀ gs : List (Gate (Walsh.WG.Ww (uB l h) (bB l h) (tW l))),
      ((gs.map (Gate.map (wLay P hl h hh Lr Lc Li Scc).pl)).map Gate.tof).sum =
        (gs.map Gate.tof).sum := fun gs => by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun g _ => Gate.tof_map _ g
  rw [wordI_eq, Circ.tofCount_ofList]
  simp only [WordLay.wordG, List.map_append, List.sum_append, hm,
    Walsh.WG.tof_fullW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof]
  rw [tof_ldI]
  ring

/-- **The operation count of a word circuit of an invocation**: its two seed loads, the two copies
of the enable and the coherent circuit of the word (A4). -/
theorem opCount_wordI (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).opCount =
      2 * (ldI P hl h Lr Lc Li Scc desc i).length + 2 +
        (Walsh.WG.fullW (uB l h) (bB l h) (tW l)
          (qW_ne_zero hl (Nat.lt_succ_of_le hh))).length := by
  rw [wordI_eq, Circ.opCount_ofList]
  simp only [WordLay.wordG, List.length_append, List.length_map, List.length_singleton]
  ring

include hl hh in
/-- The seed bits of a basis word: at most `68 n³`, `n = l + 1`. -/
lemma rS_le_cube : rS l h ≤ 68 * (l + 1) ^ 3 :=
  walshFamily_r_le hl (Nat.lt_succ_of_le hh)

include hl hh in
/-- The operations of the coherent circuit of the word (A4) at the invocation: three times their
number is at most `4096 n⁴`, `n = l + 1`. -/
lemma opW_tW_le : 3 * Walsh.WG.opW (tW l) (uB l h + bB l h) ≤ 4096 * (l + 1) ^ 4 := by
  have hq := (bal_conds hl (Nat.lt_succ_of_le hh)).2.2
  exact coherent_ops_le (n := l + 1) (by omega) (by omega)

include hl hh in
/-- The Toffoli gates of the coherent circuit of the word (A4) at the invocation: at most
`273 n⁴`, `n = l + 1`. -/
lemma tof_fullW_tW_le :
    4 + (8 * tW l + 1) * (8 * tW l * ((uB l h + bB l h) * (uB l h + bB l h))) ≤
      273 * (l + 1) ^ 4 := by
  have hq := (bal_conds hl (Nat.lt_succ_of_le hh)).2.2
  set q := uB l h + bB l h
  set n := l + 1 with hn
  have hq' : q ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h1 : q * q ≤ n * n := Nat.mul_le_mul hq' hq'
  have ht : tW l = 2 * n := rfl
  rw [ht]
  have h2 : 8 * (2 * n) * (q * q) ≤ 16 * (n * n * n) := by nlinarith
  have h3 : (8 * (2 * n) + 1) * (8 * (2 * n) * (q * q)) ≤ (17 * n) * (16 * (n * n * n)) :=
    Nat.mul_le_mul (by omega) h2
  have h4 : 4 ≤ n * n * n * n := by nlinarith
  have e4 : n ^ 4 = n * n * n * n := by ring
  rw [e4]
  nlinarith

/-- **The Toffoli count of a word circuit, explicitly**: at most `2 · 2^{L_c} r + 273 n⁴`,
`n = l + 1`. -/
theorem tofCount_wordI_le (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).tofCount ≤ 2 * (2 ^ Lc * rS l h) + 273 * (l + 1) ^ 4 := by
  rw [tofCount_wordI]
  have := tof_fullW_tW_le hl h hh
  omega

/-- The Toffoli count of a word circuit with the seed bound: at most
`136 · 2^{L_c} n³ + 273 n⁴`, `n = l + 1`. -/
theorem tofCount_wordI_le' (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).tofCount ≤
      136 * 2 ^ Lc * (l + 1) ^ 3 + 273 * (l + 1) ^ 4 := by
  have h1 := tofCount_wordI_le P hl h hh Lr Lc Li Scc desc i
  have h2 : 2 ^ Lc * rS l h ≤ 2 ^ Lc * (68 * (l + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (rS_le_cube hl h hh)
  have e : 2 * (2 ^ Lc * (68 * (l + 1) ^ 3)) = 136 * 2 ^ Lc * (l + 1) ^ 3 := by ring
  omega

/-- **The operation count of a word circuit, uniform in the table**: the two seed loads (each two
linear maps of Eq. (228) with `a = 2^{L_r} 2^{L_i'}` inputs, `L_i'` the bits of the full child
label, and `b = 2^{L_c} r` outputs, and `b` Toffoli gates), the two copies of the enable and the
coherent circuit of the word (A4) (`Walsh.WG.length_fullW`). -/
theorem opCount_wordI_le (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).opCount ≤
      2 * (2 * ((2 ^ Lr * 2 ^ Lch P h Li + Gray.blockLen (2 ^ Lc * rS l h) - 1) /
          Gray.blockLen (2 ^ Lc * rS l h) * (3 * (2 ^ Lc * rS l h))) + 2 ^ Lc * rS l h) + 2 +
        Walsh.WG.opW (tW l) (uB l h + bB l h) := by
  rw [opCount_wordI]
  have h1 := Ext.length_extRead_le (sdT P hl h Lr Lc Li desc i) (gW' P h Lr Lc Li Scc)
    (fun c => (CallW.ro (RoC.iC c) : IW P h Lr Lc Li Scc)) (swd P h Lr Lc Li Scc)
    (sax P h Lr Lc Li Scc) (wsd P h Lr Lc Li Scc)
  have h2 := Walsh.WG.length_fullW (uB l h) (bB l h) (tW l) (qW_ne_zero hl (Nat.lt_succ_of_le hh))
  unfold ldI
  omega

/-- The operation count of a word circuit with the bound of the coherent circuit: at most
`2 (2 ⌈a / r'⌉ 3b + b) + 2 + 1366 n⁴`, `n = l + 1`, with `a = 2^{L_r} 2^{L_i'}`, `b = 2^{L_c} r`
and the block length `r'` of the reads. -/
theorem opCount_wordI_le' (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    (wordI P hl h hh Lr Lc Li Scc desc i).opCount ≤
      2 * (2 * ((2 ^ Lr * 2 ^ Lch P h Li + Gray.blockLen (2 ^ Lc * rS l h) - 1) /
          Gray.blockLen (2 ^ Lc * rS l h) * (3 * (2 ^ Lc * rS l h))) + 2 ^ Lc * rS l h) + 2 +
        1366 * (l + 1) ^ 4 := by
  have h1 := opCount_wordI_le P hl h hh Lr Lc Li Scc desc i
  have h2 := opW_tW_le hl h hh
  omega

/-- **The operation count of a word circuit** with the asymptotic bound of the linear maps
(Eq. (228)): at most `2 (2 · 9 (a b / log₂(2 + b) + b) + b) + 2 + opW`, with
`a = 2^{L_r} 2^{L_i'}` and `b = 2^{L_c} r`. -/
theorem opCount_wordI_le_logb (desc : P.DescF (F := walshFam l) (h + 1) Lr Lc Li) (i : Fin 2) :
    ((wordI P hl h hh Lr Lc Li Scc desc i).opCount : ℝ) ≤
      2 * (2 * (9 * (((2 ^ Lr * 2 ^ Lch P h Li : ℕ) : ℝ) * ((2 ^ Lc * rS l h : ℕ) : ℝ) /
        Real.logb 2 (2 + ((2 ^ Lc * rS l h : ℕ) : ℝ)) + ((2 ^ Lc * rS l h : ℕ) : ℝ))) +
          ((2 ^ Lc * rS l h : ℕ) : ℝ)) + 2 + (Walsh.WG.opW (tW l) (uB l h + bB l h) : ℝ) := by
  have h1 := Ext.opCount_extRead_le (sdT P hl h Lr Lc Li desc i) (gW' P h Lr Lc Li Scc)
    (fun c => (CallW.ro (RoC.iC c) : IW P h Lr Lc Li Scc)) (swd P h Lr Lc Li Scc)
    (sax P h Lr Lc Li Scc) (wsd P h Lr Lc Li Scc)
  rw [Circ.opCount_ofList] at h1
  have h2 := Walsh.WG.length_fullW (uB l h) (bB l h) (tW l) (qW_ne_zero hl (Nat.lt_succ_of_le hh))
  have h2' : ((Walsh.WG.fullW (uB l h) (bB l h) (tW l)
      (qW_ne_zero hl (Nat.lt_succ_of_le hh))).length : ℝ) ≤
      (Walsh.WG.opW (tW l) (uB l h + bB l h) : ℝ) := by exact_mod_cast h2
  rw [opCount_wordI]
  unfold ldI
  push_cast at h1 h2' ⊢
  linarith

end Counts

end Level

end Graded
