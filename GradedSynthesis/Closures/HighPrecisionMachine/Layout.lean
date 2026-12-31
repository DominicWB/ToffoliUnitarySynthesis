import GradedSynthesis.Closures.BitMachine.Compiler.CompiledSelectIface
import GradedSynthesis.Closures.HighPrecisionMachine.Moves

/-!
# The wires of the batched selection circuit (Proposition E.1)

The circuit of Proposition E.1 selects among `2 ^ (b + J)` programs by running, for each of the
`2 ^ J` groups of `2 ^ b` programs, the selection circuit of Proposition 3.1 for that group. Our
classical algorithm writes that selection circuit with fixed wire numbers, so all groups use the
wires `0, …, zone − 1`. Here `zone` counts the persistent wires of a group and `T` temporaries. We
number the wires of the complete circuit as follows, on `tot` wires.

* `0, …, 2 + (b + J) + q + w − 1`: the persistent wires in their order (modes, labels, data, work);
* `base, …, base + zone − 1`: the place to which we move whatever occupies the wires of a group;
* the last `2 J + 2` wires contain the masked mode bits of the levels of the traversal.

`pos j` is the position of every wire of the traversal of depth `j`. It is compatible with the
layout of the doubled selection (`pos_fH`, `pos_iM`), is injective (`pos_injective`) and agrees at
depth `0` with the numbering in the output of the selection compiler (`pos_zero`). The gates
`moveAll` carry the persistent wires from their positions in the complete circuit to `pos J`
(`listOp_moveAll`).
-/

open Matrix

namespace Graded.Paper.HighPrecisionMachine

open Batch CompileV3

/-- Linear arithmetic after splitting the case distinctions in the wire numbers. -/
local macro "ifs_omega" : tactic => `(tactic| first | omega | (split_ifs at * <;> omega))

section Numbers

variable (q w b J T : ℕ)

/-- The number of wires of the selection circuit of one group. -/
def zone : ℕ := 2 + b + q + w + T

/-- The first wire of the area to which we move the contents of the wires of a group. -/
def base : ℕ := zone q w b T + J

/-- The number of wires of the complete selection circuit. -/
def tot : ℕ := base q w b J T + zone q w b T + 2 * J + 2

/-- The number of temporaries of the complete selection circuit. -/
def tmp : ℕ := 2 + b + q + w + 2 * T + 2 * J + 2

/-- The position of mode bit `m` of the traversal of depth `j`. -/
def mo (j m : ℕ) : ℕ := if j = 0 then m else base q w b J T + zone q w b T + 2 * j + m

/-- The position of wire `p` after moving the contents of the wires of a group away. -/
def src (p : ℕ) : ℕ := if p < zone q w b T then base q w b J T + p else p

/-- The number in the complete circuit of the persistent wire `i` of a group. -/
def bigPos (i : ℕ) : ℕ := if i < 2 + b then i else i + J

/-- The position that holds the persistent wire `i` of a group during the traversal: masked modes
for the two mode bits, and the wire `i` itself otherwise. -/
def tgt (i : ℕ) : ℕ := if i < 2 then mo q w b J T J i else i

/-- The position of temporary `s` of the traversal of depth `j`: two masked mode bits for every
level, then the temporaries of a group. -/
def posT (j s : ℕ) : ℕ :=
  if s < 2 * j then mo q w b J T (j - 1 - s / 2) (s % 2) else 2 + b + q + w + (s - 2 * j)

/-- The position of each wire of the traversal of depth `j` over `L` label bits. -/
def pos (j L t : ℕ) : PS L (Fin q ⊕ Fin w) ⊕ Fin t → ℕ
  | .inl (.inl m) => mo q w b J T j m.1
  | .inl (.inr (.inl i)) => if i.1 < b then 2 + i.1 else src q w b J T (2 + i.1)
  | .inl (.inr (.inr (.inl d))) => 2 + b + d.1
  | .inl (.inr (.inr (.inr x))) => 2 + b + q + x.1
  | .inr s => posT q w b J T j s.1

variable {q w b J T}

/-- The positions of a half of the doubled selection. -/
lemma pos_fH (j L t : ℕ) (x : PS L (Fin q ⊕ Fin w) ⊕ Fin t) :
    pos q w b J T (j + 1) (L + 1) (2 + t)
      (Sum.map id (finSumFinEquiv (m := 2) (n := t)) (fH x)) = pos q w b J T j L t x := by
  rcases x with (m | (i | (d | x))) | s
  · have := m.2
    simp only [fH, hS, iM, Sum.elim_inl, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_left,
      pos, posT, Fin.val_castAdd]
    rw [if_pos (by omega), show j + 1 - 1 - m.1 / 2 = j by omega, Nat.mod_eq_of_lt this]
  · simp [fH, hS, iM, pos]
  · simp [fH, hS, iM, pos]
  · simp [fH, hS, iM, pos]
  · simp only [fH, iM, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_right, pos, posT,
      Fin.val_natAdd]
    by_cases h : s.1 < 2 * j
    · rw [if_pos (by omega), if_pos h, show j + 1 - 1 - (2 + s.1) / 2 = j - 1 - s.1 / 2 by omega,
        show (2 + s.1) % 2 = s.1 % 2 by omega]
    · rw [if_neg (by omega), if_neg h]
      omega

/-- The positions of the wires on which the masks of the doubled selection act. -/
def posQ (q w b J T j L : ℕ) : QS L (Fin q ⊕ Fin w) → ℕ
  | .inl (.inl m) => mo q w b J T (j + 1) m.1
  | .inl (.inr (.inl i)) => if i.1 < b then 2 + i.1 else src q w b J T (2 + i.1)
  | .inl (.inr (.inr (.inl d))) => 2 + b + d.1
  | .inl (.inr (.inr (.inr x))) => 2 + b + q + x.1
  | .inr m => mo q w b J T j m.1

/-- The positions of the middle layout of the doubled selection. -/
lemma pos_iM (j L t : ℕ) (x : QS L (Fin q ⊕ Fin w)) :
    pos q w b J T (j + 1) (L + 1) (2 + t)
      (Sum.map id (finSumFinEquiv (m := 2) (n := t)) (iM x)) = posQ q w b J T j L x := by
  rcases x with (m | (i | (d | x))) | m
  · rfl
  · rfl
  · rfl
  · rfl
  · have := m.2
    simp only [iM, Sum.elim_inr, Sum.map_inr, finSumFinEquiv_apply_left,
      pos, posT, posQ, Fin.val_castAdd]
    rw [if_pos (by omega), show j + 1 - 1 - m.1 / 2 = j by omega, Nat.mod_eq_of_lt this]

/-- Every position is a wire of the complete circuit. -/
lemma pos_lt {j L t : ℕ} (hj : j ≤ J) (hL : L = b + j) (ht : t = 2 * j + T)
    (x : PS L (Fin q ⊕ Fin w) ⊕ Fin t) : pos q w b J T j L t x < tot q w b J T := by
  rcases x with (m | (i | (d | x))) | s <;>
    simp only [pos, posT, mo, src, base, zone, tot]
  · have := m.2; ifs_omega
  · have := i.2; ifs_omega
  · have := d.2; ifs_omega
  · have := x.2; ifs_omega
  · have := s.2; ifs_omega

/-- Different wires of the traversal have different positions. -/
lemma pos_injective {j L t : ℕ} (hj : j ≤ J) (hL : L = b + j) (ht : t = 2 * j + T) :
    Function.Injective (pos q w b J T j L t) := by
  rintro ((m₁ | (i₁ | (d₁ | x₁))) | s₁) ((m₂ | (i₂ | (d₂ | x₂))) | s₂) h <;>
    simp only [pos, posT, mo, src, base, zone] at h
  · have := m₁.2; have := m₂.2
    exact congrArg (fun x => Sum.inl (Sum.inl x)) (Fin.ext (by ifs_omega))
  · have := m₁.2; have := i₂.2; ifs_omega
  · have := m₁.2; have := d₂.2; ifs_omega
  · have := m₁.2; have := x₂.2; ifs_omega
  · have := m₁.2; have := s₂.2; ifs_omega
  · have := i₁.2; have := m₂.2; ifs_omega
  · have := i₁.2; have := i₂.2
    exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inl x))) (Fin.ext (by ifs_omega))
  · have := i₁.2; have := d₂.2; ifs_omega
  · have := i₁.2; have := x₂.2; ifs_omega
  · have := i₁.2; have := s₂.2; ifs_omega
  · have := d₁.2; have := m₂.2; ifs_omega
  · have := d₁.2; have := i₂.2; ifs_omega
  · exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inl x)))) (Fin.ext (by ifs_omega))
  · have := d₁.2; have := x₂.2; ifs_omega
  · have := d₁.2; have := s₂.2; ifs_omega
  · have := x₁.2; have := m₂.2; ifs_omega
  · have := x₁.2; have := i₂.2; ifs_omega
  · have := x₁.2; have := d₂.2; ifs_omega
  · exact congrArg (fun x => Sum.inl (Sum.inr (Sum.inr (Sum.inr x)))) (Fin.ext (by ifs_omega))
  · have := x₁.2; have := s₂.2; ifs_omega
  · have := s₁.2; have := m₂.2; ifs_omega
  · have := s₁.2; have := i₂.2; ifs_omega
  · have := s₁.2; have := d₂.2; ifs_omega
  · have := s₁.2; have := x₂.2; ifs_omega
  · have := s₁.2; have := s₂.2
    exact congrArg Sum.inr (Fin.ext (by ifs_omega))

end Numbers

section Wires

/-- The wires of a selection circuit with `t` temporaries. -/
abbrev SelW (q L t : ℕ) := PS L (Fin q ⊕ Fin (Round.concWork q)) ⊕ Fin t

lemma selWireIdx_lt (q L t : ℕ) (x : SelW q L t) :
    selWireIdx q L t x < 2 + L + q + Round.concWork q + t := by
  have hw := concWorkC_eq q
  rcases x with (m | (i | (d | x))) | s <;> simp only [selWireIdx] <;> omega

/-- Every number below the number of wires is the number of a wire. -/
lemma exists_selWireIdx {q L t x : ℕ} (hx : x < 2 + L + q + Round.concWork q + t) :
    ∃ u : SelW q L t, selWireIdx q L t u = x := by
  have hw := concWorkC_eq q
  by_cases h1 : x < 2
  · exact ⟨.inl (.inl ⟨x, h1⟩), rfl⟩
  by_cases h2 : x < 2 + L
  · exact ⟨.inl (.inr (.inl ⟨x - 2, by omega⟩)), by simp only [selWireIdx]; omega⟩
  by_cases h3 : x < 2 + L + q
  · exact ⟨.inl (.inr (.inr (.inl ⟨x - (2 + L), by omega⟩))), by simp only [selWireIdx]; omega⟩
  by_cases h4 : x < 2 + L + q + Round.concWork q
  · exact ⟨.inl (.inr (.inr (.inr ⟨x - (2 + L + q), by omega⟩))), by
      simp only [selWireIdx]; omega⟩
  · exact ⟨.inr ⟨x - (2 + L + q + Round.concWork q), by omega⟩, by
      simp only [selWireIdx]; omega⟩

/-- At depth `0` the positions are the wire numbers in the output of the selection compiler. -/
lemma pos_zero (q b J T t : ℕ) (x : SelW q b t) :
    pos q (Round.concWork q) b J T 0 b t x = selWireIdx q b t x := by
  have hw := concWorkC_eq q
  rcases x with (m | (i | (d | x))) | s <;> simp [pos, posT, mo, selWireIdx, hw]

variable (q b J T L : ℕ)

/-- The wires of the complete selection circuit for `L` label bits. -/
abbrev BigW := SelW q L (tmp q (Round.concWork q) b J T)

/-- The wire of the complete selection circuit with a given number. -/
noncomputable def wireAt : ℕ → BigW q b J T L :=
  haveI : Nonempty (BigW q b J T L) := ⟨.inl (.inl 0)⟩
  Function.invFun (selWireIdx q L (tmp q (Round.concWork q) b J T))

variable {q b J T L}

lemma wireAt_num (u : BigW q b J T L) : wireAt q b J T L (selWireIdx q L _ u) = u :=
  haveI : Nonempty (BigW q b J T L) := ⟨.inl (.inl 0)⟩
  Function.leftInverse_invFun (selWireIdx_injective q L _) u

lemma num_wireAt (hL : L = b + J) {x : ℕ} (hx : x < tot q (Round.concWork q) b J T) :
    selWireIdx q L (tmp q (Round.concWork q) b J T) (wireAt q b J T L x) = x :=
  haveI : Nonempty (BigW q b J T L) := ⟨.inl (.inl 0)⟩
  Function.invFun_eq (exists_selWireIdx (by simp only [tot, tmp, base, zone] at *; omega))

lemma wireAt_inj (hL : L = b + J) {x y : ℕ} (hx : x < tot q (Round.concWork q) b J T)
    (hy : y < tot q (Round.concWork q) b J T) (h : wireAt q b J T L x = wireAt q b J T L y) :
    x = y := by
  rw [← num_wireAt hL hx, h, num_wireAt hL hy]

/-- The placement of the traversal of depth `j` on the wires of the complete circuit. -/
noncomputable def place (q b J T L j l t : ℕ) (x : SelW q l t) : BigW q b J T L :=
  wireAt q b J T L (pos q (Round.concWork q) b J T j l t x)

lemma place_injective (hL : L = b + J) {j l t : ℕ} (hj : j ≤ J) (hl : l = b + j)
    (ht : t = 2 * j + T) : Function.Injective (place q b J T L j l t) := fun _ _ h =>
  pos_injective hj hl ht (wireAt_inj hL (pos_lt hj hl ht _) (pos_lt hj hl ht _) h)

/-- The gates that carry the persistent wires to their positions in the traversal: move the wires
of a group away, then move its persistent wires to their positions. -/
noncomputable def moveAll (q b J T L : ℕ) : List (Gate (BigW q b J T L)) :=
  moveG (fun i : Fin (zone q (Round.concWork q) b T) => wireAt q b J T L i.1)
      (fun i => wireAt q b J T L (base q (Round.concWork q) b J T + i.1)) ++
    moveG (fun i : Fin (2 + b + q + Round.concWork q) =>
        wireAt q b J T L (src q (Round.concWork q) b J T (bigPos b J i.1)))
      (fun i => wireAt q b J T L (tgt q (Round.concWork q) b J T i.1))

lemma moveAll_classical : ∀ g ∈ moveAll q b J T L, Circ.Classical g := fun g hg =>
  (List.mem_append.1 hg).elim (moveG_classical _ _ g) (moveG_classical _ _ g)

lemma moveAll_tof : ∀ g ∈ moveAll q b J T L, g.tof = 0 := fun g hg =>
  (List.mem_append.1 hg).elim (moveG_tof _ _ g) (moveG_tof _ _ g)

lemma length_moveAll : (moveAll q b J T L).length =
    2 * (2 * (2 + b + q + Round.concWork q) + T) := by
  rw [moveAll, List.length_append, length_moveG, length_moveG, zone]
  ring

private lemma first_ne (hL : L = b + J) (i j : Fin (zone q (Round.concWork q) b T)) :
    wireAt q b J T L i.1 ≠ wireAt q b J T L (base q (Round.concWork q) b J T + j.1) := fun h => by
  have := i.2; have := j.2
  have := wireAt_inj hL (by simp only [tot, base]; ifs_omega) (by simp only [tot]; ifs_omega) h
  simp only [base] at this
  ifs_omega

private lemma second_ne (hL : L = b + J) (i j : Fin (2 + b + q + Round.concWork q)) :
    wireAt q b J T L (src q (Round.concWork q) b J T (bigPos b J i.1)) ≠
      wireAt q b J T L (tgt q (Round.concWork q) b J T j.1) := fun h => by
  have := i.2; have := j.2
  have := wireAt_inj hL (by simp only [src, bigPos, tot, base, zone]; ifs_omega)
    (by simp only [tgt, mo, tot, base, zone]; ifs_omega) h
  simp only [src, bigPos, tgt, mo, base, zone] at this
  ifs_omega

lemma moveAll_elem (hL : L = b + J) : ∀ g ∈ moveAll q b J T L, g.Elem := fun g hg =>
  (List.mem_append.1 hg).elim (moveG_elem (first_ne hL) g) (moveG_elem (second_ne hL) g)

/-- **The move gates carry the persistent wires of the complete circuit to their positions in the
traversal of depth `J`.** -/
theorem listOp_moveAll (hL : L = b + J) {t : ℕ} (ht : t = 2 * J + T) :
    Circ.listOp (moveAll q b J T L) *
        cleanEmb (PS L (Fin q ⊕ Fin (Round.concWork q))) (Fin (tmp q (Round.concWork q) b J T)) =
      bemb (zeroExt (place q b J T L J L t ∘ Sum.inl)) := by
  have hw := concWorkC_eq q
  have hnum : ∀ u : PS L (Fin q ⊕ Fin (Round.concWork q)),
      selWireIdx q L (tmp q (Round.concWork q) b J T) (.inl u) <
        2 + L + q + Round.concWork q := fun u => by
    rcases u with m | (i | (d | x)) <;> simp only [selWireIdx] <;> ifs_omega
  have hsrc : Function.Injective fun u : PS L (Fin q ⊕ Fin (Round.concWork q)) =>
      wireAt q b J T L (src q (Round.concWork q) b J T
        (selWireIdx q L (tmp q (Round.concWork q) b J T) (.inl u))) := fun u v h => by
    have hu := hnum u; have hv := hnum v
    have h := wireAt_inj hL (by simp only [src, tot, base, zone]; ifs_omega)
      (by simp only [src, tot, base, zone]; ifs_omega) h
    refine Sum.inl_injective (selWireIdx_injective q L (tmp q (Round.concWork q) b J T) ?_)
    simp only [src, base, zone] at h
    ifs_omega
  have e₁ := listOp_moveG_mul_bemb
    (c := fun i : Fin (zone q (Round.concWork q) b T) => wireAt q b J T L i.1)
    (t := fun i => wireAt q b J T L (base q (Round.concWork q) b J T + i.1))
    (f := (Sum.inl : _ → BigW q b J T L))
    (f' := fun u => wireAt q b J T L
      (src q (Round.concWork q) b J T (selWireIdx q L (tmp q (Round.concWork q) b J T) (.inl u))))
    (fun i j h => Fin.ext (wireAt_inj hL (by have := i.2; simp only [tot, base]; ifs_omega)
      (by have := j.2; simp only [tot, base]; ifs_omega) h))
    (fun i j h => Fin.ext (Nat.add_left_cancel (wireAt_inj hL
      (by have := i.2; simp only [tot]; ifs_omega) (by have := j.2; simp only [tot]; ifs_omega) h)))
    (first_ne hL) Sum.inl_injective
    hsrc
    (fun u j h => by
      have hu := hnum u; have := j.2
      have h := congrArg (selWireIdx q L _) h
      rw [num_wireAt hL (by simp only [tot]; ifs_omega)] at h
      simp only [base, zone] at h
      ifs_omega)
    (fun u j h => by
      have h := congrArg (selWireIdx q L _) h
      have := j.2
      rw [num_wireAt hL (by simp only [tot, base]; ifs_omega)] at h
      change wireAt q b J T L _ = _
      rw [h, src, if_pos j.2])
    (fun u h => by
      have hu : ¬ selWireIdx q L (tmp q (Round.concWork q) b J T) (.inl u) <
          zone q (Round.concWork q) b T := fun hlt => h ⟨_, hlt⟩ (wireAt_num _).symm
      change wireAt q b J T L _ = _
      rw [src, if_neg hu, wireAt_num])
  have e₂ := listOp_moveG_mul_bemb
    (c := fun i : Fin (2 + b + q + Round.concWork q) =>
      wireAt q b J T L (src q (Round.concWork q) b J T (bigPos b J i.1)))
    (t := fun i => wireAt q b J T L (tgt q (Round.concWork q) b J T i.1))
    (f := fun u : PS L (Fin q ⊕ Fin (Round.concWork q)) => wireAt q b J T L
      (src q (Round.concWork q) b J T (selWireIdx q L (tmp q (Round.concWork q) b J T) (.inl u))))
    (f' := place q b J T L J L t ∘ Sum.inl)
    (fun i j h => by
      have := i.2; have := j.2
      have h := wireAt_inj hL (by simp only [src, bigPos, tot, base, zone]; ifs_omega)
        (by simp only [src, bigPos, tot, base, zone]; ifs_omega) h
      refine Fin.ext ?_
      simp only [src, bigPos, base, zone] at h
      ifs_omega)
    (fun i j h => by
      have := i.2; have := j.2
      have h := wireAt_inj hL (by simp only [tgt, mo, tot, base, zone]; ifs_omega)
        (by simp only [tgt, mo, tot, base, zone]; ifs_omega) h
      refine Fin.ext ?_
      simp only [tgt, mo, base, zone] at h
      ifs_omega)
    (second_ne hL)
    hsrc
    ((place_injective hL le_rfl hL ht).comp Sum.inl_injective)
    (fun u j h => by
      have hu := hnum u; have := j.2
      have h := wireAt_inj hL (by simp only [src, tot, base, zone]; ifs_omega)
        (by simp only [tgt, mo, tot, base, zone]; ifs_omega) h
      simp only [src, tgt, mo, base, zone] at h
      ifs_omega)
    (fun u j h => by
      have hu := hnum u; have := j.2
      have h := wireAt_inj hL (by simp only [src, tot, base, zone]; ifs_omega)
        (by simp only [src, bigPos, tot, base, zone]; ifs_omega) h
      refine congrArg (wireAt q b J T L) ?_
      rcases u with m | (i | (d | x)) <;> [have := m.2; have := i.2; have := d.2; have := x.2] <;>
        simp only [selWireIdx, src, bigPos, tgt, mo, base, zone, pos] at h ⊢ <;> ifs_omega)
    (fun u h => by
      have hu := hnum u
      refine congrArg (wireAt q b J T L) ?_
      by_contra hne
      rcases u with m | (i | (d | x))
      · exact h ⟨m.1, by have := m.2; ifs_omega⟩ (by
          have := m.2
          refine congrArg (fun x => wireAt q b J T L (src q (Round.concWork q) b J T x)) ?_
          simp only [selWireIdx, bigPos]; ifs_omega)
      · by_cases hi : i.1 < b
        · exact h ⟨2 + i.1, by ifs_omega⟩ (by
            refine congrArg (fun x => wireAt q b J T L (src q (Round.concWork q) b J T x)) ?_
            simp only [selWireIdx, bigPos]; ifs_omega)
        · exact hne (by simp only [selWireIdx, pos, if_neg hi])
      · exact h ⟨2 + b + d.1, by have := d.2; ifs_omega⟩ (by
          refine congrArg (fun x => wireAt q b J T L (src q (Round.concWork q) b J T x)) ?_
          simp only [selWireIdx, bigPos]; ifs_omega)
      · exact h ⟨2 + b + q + x.1, by have := x.2; ifs_omega⟩ (by
          refine congrArg (fun x => wireAt q b J T L (src q (Round.concWork q) b J T x)) ?_
          simp only [selWireIdx, bigPos]; ifs_omega))
  rw [moveAll, Circ.listOp_append, Matrix.mul_assoc, cleanEmb_eq, e₁, e₂]

end Wires

end Graded.Paper.HighPrecisionMachine
