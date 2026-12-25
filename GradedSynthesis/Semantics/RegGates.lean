import GradedSynthesis.Semantics.Registers
import GradedSynthesis.Semantics.Classical

/-!
# Gate layers on registers

For registers `r, c, t : Fin m → ι`:

* `cxReg c t` — CNOTs `c i → t i`: `z ↦ z[t := z_t ⊕ z_c]`;
* `xReg r u` — `X^u` on `r`: `z ↦ z[r := z_r ⊕ u]`;
* `zReg r v` — `Z^v` on `r`: phase `(-1)^{v·z_r}`;
* `czReg F a b` — `D_F`: phase `(-1)^{z_aᵀ F z_b}`;
* `hReg r` — Hadamards on `r`: entries `2^{-m/2} (-1)^{z_r · z'_r}`.
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

namespace Circ

/-! ### Lists of CNOT gates -/

/-- A CNOT gate from a (control, target) pair. -/
def cnotOf (p : ι × ι) : Gate ι := Gate.cnot p.1 p.2

/-- The CNOT layer on a list of pairs computes, at each wire, the XOR with its control. -/
def cxApply (ps : List (ι × ι)) (z : Bits ι) (v : ι) : Bool :=
  ps.foldr (fun p acc => if p.2 = v then xor (z v) (z p.1) else acc) (z v)

lemma cxApply_cons (p : ι × ι) (ps : List (ι × ι)) (z : Bits ι) (v : ι) :
    cxApply (p :: ps) z v = if p.2 = v then xor (z v) (z p.1) else cxApply ps z v := rfl

lemma cxApply_of_not_target (ps : List (ι × ι)) (z : Bits ι) (v : ι) (hv : ∀ p ∈ ps, p.2 ≠ v) :
    cxApply ps z v = z v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [cxApply, List.foldr_cons] at ih ⊢
    rw [if_neg (hv p List.mem_cons_self), ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))]

lemma cxApply_of_target (ps : List (ι × ι)) (z : Bits ι) (p : ι × ι) (hp : p ∈ ps)
    (hnd : (ps.map Prod.snd).Nodup) : cxApply ps z p.2 = xor (z p.2) (z p.1) := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [cxApply, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [if_pos rfl]
    · have hne : q.2 ≠ p.2 := fun h => hnd.1 ⟨p, hp, h.symm⟩
      rw [if_neg hne, ih hp hnd.2]

/-- Semantics of a CNOT layer whose controls are never targets and whose targets are
distinct. -/
lemma listFn_cnotLayer (ps : List (ι × ι)) (hct : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2)
    (hnd : (ps.map Prod.snd).Nodup) (z : Bits ι) :
    listFn (ps.map cnotOf) z = cxApply ps z := by
  induction ps generalizing z with
  | nil => funext v; rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    funext v
    simp only [List.map_cons, listFn_cons, Function.comp_apply]
    rw [ih (fun a ha b hb => hct a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      hnd.2]
    have hp := hct p List.mem_cons_self p List.mem_cons_self
    have hfn : (cnotOf p).fn z = Function.update z p.2 (xor (z p.2) (z p.1)) := by
      simp [cnotOf, Gate.fn, cnotFun, hp]
    rw [hfn, cxApply_cons]
    by_cases hv : p.2 = v
    · subst hv
      rw [if_pos rfl, cxApply_of_not_target]
      · simp
      · intro q hq h; exact hnd.1 ⟨q, hq, h⟩
    · rw [if_neg hv]
      -- the update at `p.2` affects neither the controls of `ps` nor `v`
      have key : ∀ (qs : List (ι × ι)), (∀ q ∈ qs, q.1 ≠ p.2) →
          cxApply qs (Function.update z p.2 (xor (z p.2) (z p.1))) v = cxApply qs z v := by
        intro qs hqs
        induction qs with
        | nil => simp [cxApply, Function.update_of_ne (Ne.symm hv)]
        | cons q qs ihq =>
          rw [cxApply_cons, cxApply_cons, ihq (fun a ha => hqs a (List.mem_cons_of_mem _ ha)),
            Function.update_of_ne (Ne.symm hv), Function.update_of_ne (hqs q List.mem_cons_self)]
      exact key ps (fun q hq => hct q (List.mem_cons_of_mem _ hq) p List.mem_cons_self)

lemma cnotLayer_classical (ps : List (ι × ι)) : ∀ g ∈ ps.map cnotOf, Classical g := by
  intro g hg
  simp only [List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  trivial

/-! ### Register layers -/

/-- CNOTs from register `c` into register `t`. -/
def cxReg (c t : Fin m → ι) : List (Gate ι) :=
  ((List.finRange m).map fun i => (c i, t i)).map cnotOf

/-- Hadamards on a register. -/
def hReg (r : Fin m → ι) : List (Gate ι) := hLayer (List.ofFn r)

/-- `X^u` on a register. -/
def xReg (r : Fin m → ι) (u : Bits (Fin m)) : List (Gate ι) :=
  ((List.finRange m).filter fun i => u i).map fun i => Gate.x (r i)

/-- `Z^v` on a register. -/
def zReg (r : Fin m → ι) (v : Bits (Fin m)) : List (Gate ι) :=
  ((List.finRange m).filter fun i => v i).map fun i => Gate.z (r i)

/-- The coefficient module `D_F : |a, b⟩ ↦ (-1)^{aᵀ F b} |a, b⟩` on two registers. -/
def czReg {m' : ℕ} (F : Matrix (Fin m) (Fin m') (ZMod 2)) (a : Fin m → ι) (b : Fin m' → ι) :
    List (Gate ι) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange m').filter fun j => F i j = 1).map fun j => Gate.cz (a i) (b j)

lemma cxReg_classical (c t : Fin m → ι) : ∀ g ∈ cxReg c t, Classical g :=
  cnotLayer_classical _

lemma xReg_classical (r : Fin m → ι) (u : Bits (Fin m)) : ∀ g ∈ xReg r u, Classical g := by
  intro g hg
  simp only [xReg, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  trivial

lemma listFn_cxReg {c t : Fin m → ι} (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    (z : Bits ι) : listFn (cxReg c t) z = regSet t (bxor (z ∘ t) (z ∘ c)) z := by
  unfold cxReg
  have hnd : (((List.finRange m).map fun i => (c i, t i)).map Prod.snd).Nodup := by
    rw [List.map_map]
    exact (List.nodup_finRange m).map ht
  rw [listFn_cnotLayer _ ?_ hnd]
  · funext v
    by_cases hv : ∃ i, t i = v
    · obtain ⟨i, rfl⟩ := hv
      rw [regSet_apply_image ht]
      have := cxApply_of_target ((List.finRange m).map fun i => (c i, t i)) z (c i, t i)
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩) hnd
      simpa [bxor] using this
    · rw [regSet_apply_of_not_mem _ _ _ hv, cxApply_of_not_target]
      intro p hp hpv
      simp only [List.mem_map] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact hv ⟨i, hpv⟩
  · intro p hp q hq
    simp only [List.mem_map] at hp hq
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨j, _, rfl⟩ := hq
    exact hct i j

lemma listOp_cxReg {c t : Fin m → ι} (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) :
    listOp (cxReg c t) = mono (fun z => regSet t (bxor (z ∘ t) (z ∘ c)) z) fun _ => 1 := by
  rw [listOp_classical _ (cxReg_classical c t)]
  congr 1
  funext z
  exact listFn_cxReg ht hct z

lemma listFn_xReg {r : Fin m → ι} (hr : Function.Injective r) (u : Bits (Fin m)) (z : Bits ι) :
    listFn (xReg r u) z = regSet r (bxor (z ∘ r) u) z := by
  unfold xReg
  -- induct over an arbitrary sublist of distinct indices
  have key : ∀ (is : List (Fin m)), is.Nodup → ∀ z : Bits ι,
      listFn (is.map fun i => Gate.x (r i)) z =
        regSet r (fun i => if i ∈ is then !(z (r i)) else z (r i)) z := by
    intro is hnd
    induction is with
    | nil =>
      intro z
      simp only [List.map_nil, listFn_nil, id, List.not_mem_nil, if_false]
      exact (regSet_self hr z).symm
    | cons i is ih =>
      intro z
      have hi : i ∉ is := (List.nodup_cons.1 hnd).1
      simp only [List.map_cons, listFn_cons, Function.comp_apply]
      rw [ih (List.nodup_cons.1 hnd).2]
      have hfn : (Gate.x (r i)).fn z = Function.update z (r i) (!z (r i)) := rfl
      rw [hfn]
      funext v
      by_cases hv : ∃ j, r j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [regSet_apply_image hr, regSet_apply_image hr]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · have hrji : r j ≠ r i := fun h => hji (hr h)
          simp only [Function.update_of_ne hrji, List.mem_cons, hji, false_or]
      · rw [regSet_apply_of_not_mem _ _ _ hv, regSet_apply_of_not_mem _ _ _ hv,
          Function.update_of_ne]
        rintro rfl; exact hv ⟨i, rfl⟩
  rw [key _ ((List.nodup_finRange m).filter _)]
  congr 1
  funext i
  simp only [List.mem_filter, List.mem_finRange, true_and, bxor, Function.comp_apply]
  cases u i <;> simp

lemma listOp_xReg {r : Fin m → ι} (hr : Function.Injective r) (u : Bits (Fin m)) :
    listOp (xReg r u) = mono (fun z => regSet r (bxor (z ∘ r) u) z) fun _ => 1 := by
  rw [listOp_classical _ (xReg_classical r u)]
  congr 1
  funext z
  exact listFn_xReg hr u z

/-- Phase of a list of diagonal gates. -/
lemma listPh_diag {gs : List (Gate ι)} (h : Diag gs) (z : Bits ι) :
    listPh gs z = (gs.map fun g => g.ph z).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [listPh, List.map_cons, List.prod_cons]
    rw [(h g List.mem_cons_self).2, id, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    ring

lemma zReg_diag (r : Fin m → ι) (v : Bits (Fin m)) : Diag (zReg r v) := by
  intro g hg
  simp only [zReg, List.mem_map] at hg
  obtain ⟨i, _, rfl⟩ := hg
  exact ⟨rfl, rfl⟩

lemma czReg_diag {m' : ℕ} (F : Matrix (Fin m) (Fin m') (ZMod 2)) (a : Fin m → ι)
    (b : Fin m' → ι) : Diag (czReg F a b) := by
  intro g hg
  simp only [czReg, List.mem_flatMap, List.mem_map] at hg
  obtain ⟨i, _, j, _, rfl⟩ := hg
  exact ⟨rfl, rfl⟩

lemma phaseOn_neg_one (t : ι) (z : Bits ι) : phaseOn t (-1) z = sgn (bv (z t)) := by
  unfold phaseOn; cases z t <;> simp

lemma czPhase_eq (a b : ι) (z : Bits ι) : czPhase a b z = sgn (bv (z a) * bv (z b)) := by
  unfold czPhase; cases z a <;> cases z b <;> simp

lemma sum_map_filter_list {α : Type*} (l : List α) (p : α → Bool) (f : α → ZMod 2) :
    ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a
    · simp [ha, ih]
    · simp [ha, ih]

lemma sum_map_filter_finRange (p : Fin m → Bool) (f : Fin m → ZMod 2) :
    (((List.finRange m).filter p).map f).sum = ∑ i, if p i then f i else 0 := by
  rw [sum_map_filter_list, Fin.sum_univ_def]

lemma prod_map_sgn {α : Type*} (l : List α) (f : α → ZMod 2) :
    (l.map fun x => sgn (f x)).prod = sgn (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, sgn_add]

lemma listOp_zReg (r : Fin m → ι) (v : Bits (Fin m)) :
    listOp (zReg r v) = mono id fun z => sgn (zdot v (z ∘ r)) := by
  rw [listOp_eq_mono _ (fun g hg => (zReg_diag r v g hg).1), listFn_diag (zReg_diag r v)]
  congr 1
  funext z
  rw [listPh_diag (zReg_diag r v)]
  simp only [zReg, List.map_map]
  have : ((fun g : Gate ι => g.ph z) ∘ fun i => Gate.z (r i)) =
      fun i => sgn (bv (z (r i))) := by
    funext i; exact phaseOn_neg_one (r i) z
  rw [this, prod_map_sgn]
  congr 1
  rw [sum_map_filter_finRange]
  unfold zdot
  apply Finset.sum_congr rfl
  intro i _
  cases v i <;> simp

/-- The binary bilinear form `xᵀ F y`. -/
def zbil {m' : ℕ} (F : Matrix (Fin m) (Fin m') (ZMod 2)) (x : Bits (Fin m)) (y : Bits (Fin m')) :
    ZMod 2 :=
  ∑ i, ∑ j, F i j * bv (x i) * bv (y j)

lemma prod_flatMap' {α β : Type*} [CommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma zmod2_eq_one_iff_ne_zero (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma listOp_czReg {m' : ℕ} (F : Matrix (Fin m) (Fin m') (ZMod 2)) (a : Fin m → ι)
    (b : Fin m' → ι) :
    listOp (czReg F a b) = mono id fun z => sgn (zbil F (z ∘ a) (z ∘ b)) := by
  rw [listOp_eq_mono _ (fun g hg => (czReg_diag F a b g hg).1), listFn_diag (czReg_diag F a b)]
  congr 1
  funext z
  rw [listPh_diag (czReg_diag F a b)]
  simp only [czReg, List.map_flatMap, List.map_map]
  rw [prod_flatMap']
  have h1 : ∀ i : Fin m, (((List.finRange m').filter fun j => F i j = 1).map
      ((fun g : Gate ι => g.ph z) ∘ fun j => Gate.cz (a i) (b j))).prod =
      sgn (∑ j, F i j * bv (z (a i)) * bv (z (b j))) := by
    intro i
    have : ((fun g : Gate ι => g.ph z) ∘ fun j => Gate.cz (a i) (b j)) =
        fun j => sgn (bv (z (a i)) * bv (z (b j))) := by
      funext j; exact czPhase_eq (a i) (b j) z
    rw [this, prod_map_sgn]
    congr 1
    rw [sum_map_filter_finRange]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hF : F i j = 1
    · simp [hF]
    · have h0 : F i j = 0 := by
        rcases zmod2_cases (F i j) with h | h
        · exact h
        · exact absurd h hF
      simp [hF, h0]
  simp only [h1]
  rw [prod_map_sgn, ← Fin.sum_univ_def]
  rfl

lemma hadamardMat_eq (a b : Bool) : hadamardMat a b = invSqrt2 * sgn (bv a * bv b) := by
  cases a <;> cases b <;> simp [hadamardMat]

lemma listOp_hReg {r : Fin m → ι} (hr : Function.Injective r) (z z' : Bits ι) :
    listOp (hReg r) z z' =
      if (∀ v, (¬∃ i, r i = v) → z v = z' v) then invSqrt2 ^ m * sgn (zdot (z ∘ r) (z' ∘ r))
      else 0 := by
  unfold hReg
  rw [listOp_hLayer _ (List.nodup_ofFn.2 hr)]
  have hmem : ∀ v, v ∉ List.ofFn r ↔ ¬∃ i, r i = v := by
    intro v; rw [List.mem_ofFn]
  simp only [hmem]
  congr 1
  rw [List.map_ofFn]
  simp only [Function.comp_def, hadamardMat_eq]
  rw [List.prod_ofFn]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← sgn_sum]
  rfl

end Circ

end Graded
