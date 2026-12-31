import GradedSynthesis.Micro.Scan
import GradedSynthesis.Prog.Leaf

/-!
# The microleaf decoder as a Boolean program

The leaf program of integer coefficients `n_q` is stored in unary (Section 5.4, the leaf
strings): one block `[sign] 1^{|n_q|} [0]` per coordinate in the public order
(`Prog.coordOf`), padded with zeros to the common length `K` (`encL`).

The decoder is a Boolean straight-line program with inputs the `K` program bits and the `m`
address bits: two constants, then the decoder scan `lookB` (`Micro/Scan.lean`) with `B = 0`
remainder bits (pure unary blocks), `k2 = 2 bexp + 1` coordinate index bits and an `m`-bit counter
started at the address value. Its outputs are the found flag, the coordinate index bits and the
sign (`DecO`).

* `decP_eval`: the outputs encode (`decOut`) the lookup state `decL p a` of the abstract scan;
* `decL_encL`: on the unary encoding of coefficients that fits into `K` bits, the scan's lookup
  state is the leaf circuit's address decoder `Prog.asg` (Section 5.4: a single reversible
  scan of the program bits computes, from the index and the program, either an unused-index
  indicator or a row, a column and a phase).
-/

namespace Graded

namespace Micro

open SLP

section Dec

variable (bexp m K : ℕ)

/-- Decoder outputs: found flag, coordinate index bits, sign. -/
abbrev DecO (bexp : ℕ) := Unit ⊕ (Fin (Prog.k2 bexp) ⊕ Unit)

/-- The scan of the program bits (signals `0, …, K-1`) for the address (signals
`K, …, K+m-1`), placed after the two constants (signals `K+m`, `K+m+1`). -/
def decLook : List G × SS :=
  lookB 0 (Prog.k2 bexp) m 0 K (K + m) (K + m + 1) (fun _ => 0) (fun i => i) (fun j => K + j)
    (K + m + 2)

/-- The decoder's gates. -/
def decGates : List G := [gConst false, gConst true] ++ (decLook bexp m K).1

/-- Output signal indices. -/
def decOutIdx : DecO bexp → ℕ
  | .inl _ => (decLook bexp m K).2.fd
  | .inr (.inl i) => (decLook bexp m K).2.ob i
  | .inr (.inr _) => (decLook bexp m K).2.os

lemma length_decGates :
    (decGates bexp m K).length = 2 + lookLen (Prog.k2 bexp) m 0 K := by
  simp only [decGates, List.length_append, List.length_cons, List.length_nil, decLook,
    length_lookB]

/-- The specification of the decoder's signals for arbitrary inputs. -/
lemma dec_spec (e : ℕ → Bool) :
    SSLt 0 (Prog.k2 bexp) m (decLook bexp m K).2 (K + m + 2 + lookLen (Prog.k2 bexp) m 0 K) ∧
    Enc 0 (Prog.k2 bexp) m (val (K + m) (decGates bexp m K) e) (decLook bexp m K).2
      (frun 0 (2 ^ Prog.k2 bexp)
        ⟨0, 0, false, .rem (bv m fun i => val (K + m) (decGates bexp m K) e (K + i))⟩
        (bodyBits (val (K + m) (decGates bexp m K) e) (fun i => i) K)) := by
  set V := val (K + m) (decGates bexp m K) e with hVdef
  have hc := consC_val (K + m) (decGates bexp m K) e
  rw [← hVdef, decGates, consC_append] at hc
  obtain ⟨h01, hl⟩ := hc
  have hV0 : V (K + m) = false := by
    have := h01 0 (by simp)
    simpa [evq_gConst] using this
  have hV1 : V (K + m + 1) = true := by
    have := h01 1 (by simp)
    simpa [evq_gConst] using this
  simp only [List.length_cons, List.length_nil] at hl
  have h := lookB_spec (B := 0) (k2 := Prog.k2 bexp) (w := m) (ns := 0) (Kb := K) (f0 := K + m)
    (t1 := K + m + 1) (sx := fun _ => 0) (xs := fun i => i) (u := fun j => K + j)
    (n := K + m + 2) (V := V) (fun j hj => absurd hj (Nat.not_lt_zero j))
    (fun i hi => by omega) (fun i hi => by omega) (by omega) (by omega) hV0 hV1 hl
  simpa [bv, Nat.shiftRight_zero, decLook] using h

lemma decOutIdx_lt (o : DecO bexp) :
    decOutIdx bexp m K o < (K + m) + (decGates bexp m K).length := by
  obtain ⟨h, -⟩ := dec_spec bexp m K (fun _ => false)
  rw [length_decGates]
  obtain ⟨-, -, -, -, hfd, hob, hos⟩ := h
  rcases o with u | i | u
  · show (decLook bexp m K).2.fd < _
    omega
  · show (decLook bexp m K).2.ob i < _
    have := hob i i.isLt
    omega
  · show (decLook bexp m K).2.os < _
    omega

/-- **The decoder program.** -/
def decP : BProg (Fin (K + m)) (decGates bexp m K).length (DecO bexp) :=
  toBProg (K + m) (decGates bexp m K) (decOutIdx bexp m K) (decOutIdx_lt bexp m K)

/-- The decoder inputs: program bits, then address bits. -/
def decIn (p : Bits (Fin K)) (a : Bits (Fin m)) : Bits (Fin (K + m)) :=
  fun i => Fin.addCases (motive := fun _ => Bool) p a i

/-- The program bits as a list. -/
def pbits (p : Bits (Fin K)) : List Bool :=
  (List.range K).map fun i => if h : i < K then p ⟨i, h⟩ else false

/-- **The lookup state decoded from a program and an address** (the abstract scan). -/
def decL (p : Bits (Fin K)) (a : Bits (Fin m)) : LSt :=
  (frun 0 (2 ^ Prog.k2 bexp) ⟨0, 0, false, .rem (Prog.aval a)⟩ (pbits K p)).L

/-- The outputs encoding a lookup state. -/
def decOut : LSt → Bits (DecO bexp)
  | .found p s => Sum.elim (fun _ => true) (Sum.elim (fun i => p.testBit i) (fun _ => s))
  | .rem _ => fun _ => false

variable {K m} in
lemma extX_decIn_lt (p : Bits (Fin K)) (a : Bits (Fin m)) {i : ℕ} (hi : i < K) :
    extX (decIn m K p a) i = p ⟨i, hi⟩ := by
  unfold extX
  rw [dif_pos (by omega)]
  show Fin.addCases (motive := fun _ => Bool) p a ⟨i, _⟩ = _
  have e : (⟨i, by omega⟩ : Fin (K + m)) = Fin.castAdd m ⟨i, hi⟩ := rfl
  rw [e, Fin.addCases_left]

variable {K m} in
lemma extX_decIn_add (p : Bits (Fin K)) (a : Bits (Fin m)) {j : ℕ} (hj : j < m) :
    extX (decIn m K p a) (K + j) = a ⟨j, hj⟩ := by
  unfold extX
  rw [dif_pos (by omega)]
  show Fin.addCases (motive := fun _ => Bool) p a ⟨K + j, _⟩ = _
  have e : (⟨K + j, by omega⟩ : Fin (K + m)) = Fin.natAdd K ⟨j, hj⟩ := rfl
  rw [e, Fin.addCases_right]

/-- **The decoder computes the encoded lookup state.** -/
theorem decP_eval (p : Bits (Fin K)) (a : Bits (Fin m)) :
    (decP bexp m K).eval (decIn m K p a) = decOut bexp (decL bexp m K p a) := by
  funext o
  rw [decP, toBProg_eval]
  set e := extX (decIn m K p a) with he
  obtain ⟨-, hEnc⟩ := dec_spec bexp m K e
  set V := val (K + m) (decGates bexp m K) e with hV
  have hVe : ∀ i < K + m, V i = e i := fun i hi => val_of_lt _ _ hi
  have haddr : (bv m fun i => V (K + i)) = Prog.aval a := by
    unfold Prog.aval
    apply bv_congr
    intro i hi
    rw [hVe _ (by omega), he, extX_decIn_add p a hi, dif_pos hi]
  have hbody : bodyBits V (fun i => i) K = pbits K p := by
    unfold bodyBits pbits
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    show V i = _
    rw [hVe _ (by omega), he, extX_decIn_lt p a hi, dif_pos hi]
  rw [haddr, hbody] at hEnc
  obtain ⟨-, -, -, -, -, hL⟩ := hEnc
  unfold decL
  generalize (frun 0 (2 ^ Prog.k2 bexp) ⟨0, 0, false, .rem (Prog.aval a)⟩ (pbits K p)).L = L
    at hL ⊢
  cases L with
  | found oP oS =>
    obtain ⟨hfd, -, hob, hos⟩ := hL
    rcases o with u | i | u
    · exact hfd
    · exact hob i i.isLt
    · exact hos
  | rem r =>
    obtain ⟨hfd, hob, hos, -, -⟩ := hL
    rcases o with u | i | u
    · exact hfd
    · exact hob i i.isLt
    · exact hos

end Dec

/-! ### The unary encoding -/

section Enc

variable (bexp K : ℕ) (nq : Prog.LQb bexp → ℤ)

/-- The unary encoding of integer coefficients: one block `[sign] 1^{|n_q|} [0]` per coordinate
in the public order. -/
def encList : List Bool :=
  blocks 0 (Prog.sgnL nq) (fun _ => 0) (Prog.mag nq) (2 ^ Prog.k2 bexp)

/-- The encoded program, padded with zeros to `K` bits. -/
def encL : Bits (Fin K) := fun i => (encList bexp nq).getD i false

lemma length_blocks (B : ℕ) (s : ℕ → Bool) (r q : ℕ → ℕ) (N : ℕ) :
    (blocks B s r q N).length = ∑ p ∈ Finset.range N, (B + 2 + q p) := by
  induction N with
  | zero => simp [blocks]
  | succ N ih =>
    rw [blocks, List.range_succ, List.flatMap_append, List.length_append, ← blocks, ih,
      Finset.sum_range_succ]
    simp [length_blk]

/-- **Length of the encoding**: two bits per coordinate and the total interval length. -/
lemma length_encList :
    (encList bexp nq).length = 2 * 2 ^ Prog.k2 bexp + Prog.tot nq := by
  unfold encList
  rw [length_blocks, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold Prog.tot Prog.mag
  rw [← Prog.sum_coordOf (fun q => (nq q).natAbs)]
  ring

lemma pbits_encL (h : (encList bexp nq).length ≤ K) :
    pbits K (encL bexp K nq) =
      encList bexp nq ++ List.replicate (K - (encList bexp nq).length) false := by
  apply List.ext_getElem
  · simp [pbits]
    omega
  · intro i h1 h2
    simp only [pbits, List.getElem_map, List.getElem_range]
    have hiK : i < K := by simpa [pbits] using h1
    rw [dif_pos hiK]
    simp only [encL]
    rw [List.getElem_append]
    split_ifs with hl
    · rw [List.getD_eq_getElem _ _ hl]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp

/-- **The scan decodes the unary encoding**: its lookup state is the leaf circuit's address
decoder. -/
theorem decL_encL {m : ℕ} (h : (encList bexp nq).length ≤ K) (a : Bits (Fin m)) :
    decL bexp m K (encL bexp K nq) a = Prog.asg nq a := by
  unfold decL Prog.asg
  rw [pbits_encL bexp K nq h, frun_append, frun_zeros_L]
  obtain ⟨sg, hs⟩ := frun_blocks 0 (2 ^ Prog.k2 bexp) (Prog.sgnL nq) (fun _ => 0) (Prog.mag nq)
    (fun _ => by norm_num) (.rem (Prog.aval a)) (2 ^ Prog.k2 bexp) le_rfl
  unfold encList
  rw [hs]
  rfl

end Enc

end Micro

end Graded
