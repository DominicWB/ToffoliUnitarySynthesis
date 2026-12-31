import GradedSynthesis.Walsh.WordCirc

/-!
# The coherent circuit of the word (A4) (Lemma A.1 and Appendix D)

On the persistent wires `Fin 2 ⊕ (Fin r ⊕ (Fin u ⊕ Fin β))` (mode bits `μ`, the seed `ω` of
`r = seedLen (8t) (2t) (u+β)` bits, the data) and the scratch `Sw` (two enables, `2t + 1` value
registers and `2t` convolution registers of Horner evaluation), the gate list `fullW`:

1. writes the enables `f = μ₀ ∧ ¬μ₁` and `a = ¬μ₀ ∧ μ₁` (`encW`);
2. for `i = 0, …, N` (`N = 8t`) applies the sign layer `i` controlled by `f` and the sign layer
   `N − i` controlled by `a`, each by Horner evaluation, a `CZ` with the enable and the reversed
   Horner evaluation (`sgW`), and a Walsh–Hadamard layer on the data between consecutive steps
   (`bodyW`);
3. erases the enables.

**`listOp_fullW_mul`**: on clean scratch it acts as `modeSelect (walshUB u β hq t)`: the word in
the forward mode, its adjoint in the adjoint mode, the identity in the two unused modes, for
every seed and all data, coherently. Every scratch wire is restored.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Generalities -/

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma mono_id_mul_bemb {β : Type*} [Fintype β] [DecidableEq β] (θ : Bits ι → ℂ)
    (g : β → Bits ι) : mono id θ * bemb g = bemb g * diagonal fun x => θ (g x) := by
  ext z x
  rw [mul_bemb_apply, mono_apply, bemb_mul_apply, Finset.sum_eq_single x]
  · by_cases h : z = g x <;> simp [h]
  · intro b _ hb
    rw [diagonal_apply_ne _ hb]
    simp
  · simp

lemma mono_one_mul_bemb' {β : Type*} (φ : Bits ι → Bits ι) (g : β → Bits ι) :
    (mono φ (fun _ => 1) * bemb g : Matrix (Bits ι) β ℂ) = bemb (φ ∘ g) := by
  rw [bemb, mono_mul_mono, bemb]
  congr 1
  funext b
  simp

lemma listOp_reverse_mul_self {gs : List (Gate ι)} (h : ∀ g ∈ gs, Circ.Classical g) :
    Circ.listOp gs.reverse * Circ.listOp gs = 1 := by
  have := Parity.listOp_conj_mono_id h (fun _ => 1)
  rw [mono_id_one, Matrix.mul_one] at this
  rw [this]

/-- Lifting from a left summand past a basis embedding whose right part depends on wires that the
lifted operator preserves. -/
lemma liftOp_inl_mul_bemb_dep {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : Op α) (s : Bits α → Bits β) (hX : ∀ y y', X y y' ≠ 0 → s y = s y') :
    liftOp (Sum.inl : α → α ⊕ β) X * bemb (fun x => Sum.elim x (s x)) =
      bemb (fun x => Sum.elim x (s x)) * X := by
  ext z x
  rw [mul_bemb_apply, liftOp_apply Sum.inl_injective, bemb_mul_apply]
  have hag : AgreeOff Sum.inl z (Sum.elim x (s x)) ↔ z ∘ Sum.inr = s x := by
    constructor
    · intro h
      funext b
      exact h (Sum.inr b) (by rintro ⟨a, ha⟩; cases ha)
    · intro h v hv
      rcases v with a | b
      · exact absurd ⟨a, rfl⟩ hv
      · exact congrFun h b
  have hz : z = Sum.elim (z ∘ Sum.inl) (s (z ∘ Sum.inl)) ↔ z ∘ Sum.inr = s (z ∘ Sum.inl) := by
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      funext v
      rcases v with a | b
      · rfl
      · exact congrFun h b
  have hcomp : (Sum.elim x (s x) : Bits (α ⊕ β)) ∘ Sum.inl = x := rfl
  rw [hcomp, Finset.sum_eq_single (z ∘ Sum.inl)]
  · by_cases h0 : X (z ∘ Sum.inl) x = 0
    · simp [h0]
    · have hs := hX _ _ h0
      by_cases hA : AgreeOff Sum.inl z (Sum.elim x (s x))
      · rw [if_pos hA, if_pos (hz.2 ((hag.1 hA).trans hs.symm))]
      · rw [if_neg hA, if_neg (fun h => hA (hag.2 ((hz.1 h).trans hs)))]
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h]
    rfl
  · simp

/-- **Relabelling the wires** of an intertwining relation along a bijection. -/
lemma listOp_map_equiv_mul_bemb {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (gs : List (Gate ι)) {β : Type*} [Fintype β] (g : β → Bits ι) (V : Matrix β β ℂ)
    (h : Circ.listOp gs * bemb g = bemb g * V) :
    Circ.listOp (gs.map (Gate.map e)) * bemb (fun b => g b ∘ e.symm) =
      bemb (fun b => g b ∘ e.symm) * V := by
  rw [Circ.listOp_map e.injective]
  ext z b
  have hag : ∀ w : Bits κ, AgreeOff e z w := fun w k hk => absurd ⟨e.symm k, by simp⟩ hk
  rw [mul_bemb_apply, liftOp_apply e.injective, if_pos (hag _)]
  have h1 : (g b ∘ e.symm) ∘ e = g b := by
    funext v
    simp
  rw [h1]
  have h2 := congrFun (congrFun h (z ∘ e)) b
  rw [mul_bemb_apply] at h2
  rw [h2, bemb_mul_apply, bemb_mul_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have : (z ∘ e = g b') ↔ (z = g b' ∘ e.symm) := by
    constructor
    · intro h'
      funext k
      have := congrFun h' (e.symm k)
      simpa using this
    · intro h'
      rw [h']
      funext v
      simp
  simp only [this]

end Gen

/-! ### Alternating gate lists -/

/-- `zigC hs [g₀, g₁, …, g_N] = g₀ ++ hs ++ g₁ ++ hs ++ ⋯ ++ hs ++ g_N`. -/
def zigC {ι : Type*} (hs : List (Gate ι)) : List (List (Gate ι)) → List (Gate ι)
  | [] => []
  | [g] => g
  | g :: g' :: l => g ++ (hs ++ zigC hs (g' :: l))

lemma listOp_zigC_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {hs : List (Gate ι)} {E : Matrix (Bits ι) κ ℂ} {Mh : Matrix κ κ ℂ}
    (hE : Circ.listOp hs * E = E * Mh) {α : Type*} (G : α → List (Gate ι))
    (M : α → Matrix κ κ ℂ) (hG : ∀ a, Circ.listOp (G a) * E = E * M a) :
    ∀ l : List α, Circ.listOp (zigC hs (l.map G)) * E = E * zig Mh (l.map M)
  | [] => by simp [zigC, zig, Circ.listOp]
  | [a] => hG a
  | a :: b :: l => by
    have ih := listOp_zigC_mul hE G M hG (b :: l)
    simp only [List.map_cons] at ih ⊢
    simp only [zigC, zig]
    rw [Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, hG a, ← Matrix.mul_assoc,
      Matrix.mul_assoc (Circ.listOp _), hE, ← Matrix.mul_assoc, ih]
    simp only [Matrix.mul_assoc]

lemma length_zigC_le {ι : Type*} (hs : List (Gate ι)) (B : ℕ) :
    ∀ gs : List (List (Gate ι)), (∀ g ∈ gs, g.length ≤ B) →
      (zigC hs gs).length ≤ gs.length * B + (gs.length - 1) * hs.length
  | [], _ => by simp [zigC]
  | [g], h => by simpa [zigC] using h g (by simp)
  | g :: g' :: l, h => by
    have ih := length_zigC_le hs B (g' :: l) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    have hg := h g List.mem_cons_self
    simp only [zigC, List.length_append, List.length_cons] at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith

lemma mem_zigC {ι : Type*} (hs : List (Gate ι)) {g : Gate ι} :
    ∀ gs : List (List (Gate ι)), g ∈ zigC hs gs → g ∈ hs ∨ ∃ l ∈ gs, g ∈ l
  | [], h => by simp [zigC] at h
  | [l], h => Or.inr ⟨l, by simp, h⟩
  | l :: l' :: ls, h => by
    simp only [zigC, List.mem_append] at h
    rcases h with h | h | h
    · exact Or.inr ⟨l, List.mem_cons_self, h⟩
    · exact Or.inl h
    · rcases mem_zigC hs (l' :: ls) h with h' | ⟨l'', hl'', h''⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l'', List.mem_cons_of_mem _ hl'', h''⟩

/-! ### The wires -/

namespace WG

variable (u β t : ℕ)

/-- The data wires. -/
abbrev Dw : Type := Fin u ⊕ Fin β

/-- The number of seed bits. -/
abbrev rW : ℕ := seedLen (8 * t) (2 * t) (u + β)

/-- The persistent wires: two mode bits, the seed, the data. -/
abbrev Pw : Type := Fin 2 ⊕ (Fin (rW u β t) ⊕ Dw u β)

/-- The scratch: two enables, `2t + 1` value registers and `2t` convolution registers. -/
abbrev Sw : Type :=
  Fin 2 ⊕ ((Fin (2 * t + 1) × Fin (u + β)) ⊕ (Fin (2 * t) × Fin ((u + β) + (u + β))))

/-- All wires. -/
abbrev Ww : Type := Pw u β t ⊕ Sw u β t

instance : DecidableEq (Pw u β t) := inferInstanceAs (DecidableEq (Fin 2 ⊕ (Fin _ ⊕ (Fin u ⊕ Fin β))))
instance : DecidableEq (Sw u β t) := inferInstanceAs (DecidableEq (Fin 2 ⊕ ((Fin (2 * t + 1) ×
  Fin (u + β)) ⊕ (Fin (2 * t) × Fin ((u + β) + (u + β))))))
instance : DecidableEq (Ww u β t) := inferInstanceAs (DecidableEq (Pw u β t ⊕ Sw u β t))
instance : Fintype (Pw u β t) := inferInstanceAs (Fintype (Fin 2 ⊕ (Fin _ ⊕ (Fin u ⊕ Fin β))))
instance : Fintype (Sw u β t) := inferInstanceAs (Fintype (Fin 2 ⊕ ((Fin (2 * t + 1) ×
  Fin (u + β)) ⊕ (Fin (2 * t) × Fin ((u + β) + (u + β))))))
instance : Fintype (Ww u β t) := inferInstanceAs (Fintype (Pw u β t ⊕ Sw u β t))

/-- Mode wire `k`. -/
def muW (k : Fin 2) : Ww u β t := Sum.inl (Sum.inl k)

/-- Seed bit `b` of coefficient `j` of layer `ℓ`. -/
def seedW (ℓ : Fin (8 * t + 1)) (j : Fin (2 * t)) (b : Fin (u + β)) : Ww u β t :=
  Sum.inl (Sum.inr (Sum.inl (seedIdx ℓ j b)))

/-- Data bit `b` among the persistent wires (`Fin u` first, then `Fin β`). -/
def dataP (b : Fin (u + β)) : Pw u β t := Sum.inr (Sum.inr (finSumFinEquiv.symm b))

/-- Data bit `b`. -/
def dataW (b : Fin (u + β)) : Ww u β t := Sum.inl (dataP u β t b)

/-- Enable `k`: `0` forward, `1` adjoint. -/
def enW (k : Fin 2) : Ww u β t := Sum.inr (Sum.inl k)

/-- Bit `b` of value register `i`. -/
def hW (i : Fin (2 * t + 1)) (b : Fin (u + β)) : Ww u β t := Sum.inr (Sum.inr (Sum.inl (i, b)))

/-- Bit `k` of convolution register `j`. -/
def cW (j : Fin (2 * t)) (k : Fin ((u + β) + (u + β))) : Ww u β t :=
  Sum.inr (Sum.inr (Sum.inr (j, k)))

lemma dataP_injective : Function.Injective (dataP u β t) := by
  intro b b' h
  simp only [dataP, Sum.inr.injEq] at h
  exact finSumFinEquiv.symm.injective h

lemma dataW_injective : Function.Injective (dataW u β t) :=
  Sum.inl_injective.comp (dataP_injective u β t)

lemma hornerOK (ℓ : Fin (8 * t + 1)) :
    HornerOK (dataW u β t) (seedW u β t ℓ) (hW u β t) (cW u β t) where
  H_inj i b i' b' h := by
    simp only [hW, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    exact h
  C_inj j k j' k' h := by
    simp only [cW, Sum.inr.injEq, Prod.mk.injEq] at h
    exact h
  H_C _ _ _ _ := by simp [hW, cW]
  x_H _ _ _ := by simp [dataW, hW]
  x_C _ _ _ := by simp [dataW, cW]
  A_H _ _ _ _ := by simp [seedW, hW]
  A_C _ _ _ _ := by simp [seedW, cW]

/-! ### The gate lists -/

variable (hq : u + β ≠ 0)

/-- Horner evaluation of layer `ℓ` at the data. -/
noncomputable def evW (ℓ : Fin (8 * t + 1)) : List (Gate (Ww u β t)) :=
  evL hq (dataW u β t) (2 * t) (seedW u β t ℓ) (hW u β t) (cW u β t)

/-- The output bit. -/
def bit0 : Fin (u + β) := ⟨0, Nat.pos_of_ne_zero hq⟩

/-- **The sign layer `ℓ` controlled by enable `k`**: compute, `CZ`, uncompute. -/
noncomputable def sgW (ℓ : Fin (8 * t + 1)) (k : Fin 2) : List (Gate (Ww u β t)) :=
  evW u β t hq ℓ ++ [Gate.cz (enW u β t k) (hW u β t 0 (bit0 u β hq))] ++ (evW u β t hq ℓ).reverse

/-- Step `i`: the forward layer `i` and the adjoint layer `N − i`. -/
noncomputable def stepW (i : Fin (8 * t + 1)) : List (Gate (Ww u β t)) :=
  sgW u β t hq i 0 ++ sgW u β t hq (Fin.rev i) 1

/-- The `N + 1` steps with a Walsh–Hadamard layer on the data between consecutive steps. -/
noncomputable def bodyW : List (Gate (Ww u β t)) :=
  zigC (Circ.hReg (dataW u β t)) ((List.finRange (8 * t + 1)).map (stepW u β t hq))

/-- The enables `f = μ₀ ⊕ μ₀μ₁` and `a = μ₁ ⊕ μ₀μ₁`. -/
def encW : List (Gate (Ww u β t)) :=
  [Gate.cnot (muW u β t 0) (enW u β t 0), Gate.toffoli (muW u β t 0) (muW u β t 1) (enW u β t 0),
    Gate.cnot (muW u β t 1) (enW u β t 1), Gate.toffoli (muW u β t 0) (muW u β t 1) (enW u β t 1)]

/-- **The coherent circuit of the word (A4).** -/
noncomputable def fullW : List (Gate (Ww u β t)) :=
  encW u β t ++ bodyW u β t hq ++ (encW u β t).reverse

/-! ### The enables -/

/-- The enables of the modes `μ`. -/
def enV (μ : Bits (Fin 2)) (k : Fin 2) : Bool := if k = 0 then (μ 0 && !μ 1) else (!μ 0 && μ 1)

/-- The scratch after the enables are written. -/
def bgS (μ : Bits (Fin 2)) : Bits (Sw u β t) := Sum.elim (enV μ) fun _ => false

/-- The embedding after the enables are written. -/
noncomputable def E1 : Matrix (Bits (Ww u β t)) (Bits (Pw u β t)) ℂ :=
  bemb fun x => Sum.elim x (bgS u β t (x ∘ Sum.inl))

lemma encW_xgate : ∀ g ∈ encW u β t, XGate g := by
  intro g hg
  simp only [encW, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [XGate, muW, enW]

lemma encW_classical : ∀ g ∈ encW u β t, Circ.Classical g :=
  fun g hg => xgate_classical (encW_xgate u β t g hg)

lemma encW_ctl : ∀ g ∈ encW u β t, ∀ g' ∈ encW u β t, ∀ c ∈ xctl g, c ∉ g'.targets := by
  intro g hg g' hg' c hc
  simp only [encW, List.mem_cons, List.not_mem_nil, or_false] at hg hg'
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hg' with rfl | rfl | rfl | rfl <;>
    simp only [xctl, Gate.targets, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢ <;>
    rcases hc with rfl | rfl <;> simp [muW, enW]

lemma bv_and_not (a b : Bool) : bv (a && !b) = bv a + bv a * bv b := by
  cases a <;> cases b <;> decide

lemma bv_not_and (a b : Bool) : bv (!a && b) = bv b + bv a * bv b := by
  cases a <;> cases b <;> decide

lemma listFn_encW (x : Bits (Pw u β t)) :
    Circ.listFn (encW u β t) (Sum.elim x fun _ => false) =
      Sum.elim x (bgS u β t (x ∘ Sum.inl)) := by
  funext v
  apply boolZ.injective
  show bv _ = bv _
  rw [bv_listFn_xor _ (encW_xgate u β t) (encW_ctl u β t)]
  rcases v with p | k | w
  · simp [encW, Gate.targets, enW]
  · have h0 : (Sum.elim x (fun _ => false) : Bits (Ww u β t)) (muW u β t 0) = x (Sum.inl 0) := rfl
    have h1 : (Sum.elim x (fun _ => false) : Bits (Ww u β t)) (muW u β t 1) = x (Sum.inl 1) := rfl
    fin_cases k
    · simp [encW, Gate.targets, enW, xval, bgS, enV, h0, h1, bv_and_not]
    · simp [encW, Gate.targets, enW, xval, bgS, enV, h0, h1, bv_not_and]
  · simp [encW, Gate.targets, enW, bgS]

lemma listOp_encW_mul :
    Circ.listOp (encW u β t) * cleanEmb (Pw u β t) (Sw u β t) = E1 u β t := by
  rw [Circ.listOp_classical _ (encW_classical u β t), cleanEmb, mono_one_mul_bemb', E1]
  congr 1
  funext x
  exact listFn_encW u β t x

lemma listOp_encW_rev_mul :
    Circ.listOp (encW u β t).reverse * E1 u β t = cleanEmb (Pw u β t) (Sw u β t) := by
  rw [← listOp_encW_mul, ← Matrix.mul_assoc, listOp_reverse_mul_self (encW_classical u β t),
    Matrix.one_mul]

/-! ### The sign layers -/

/-- The sign layer `ℓ` of the seed `ω` on the data wires. -/
noncomputable def Sx (ω : Bits (Fin (rW u β t))) (ℓ : Fin (8 * t + 1)) : Op (Dw u β) :=
  reindex (wireBits u β).symm (wireBits u β).symm
    (signMat (gfPhi (u + β) hq) (gfBit (u + β) hq) (seedEquiv (gfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ))

lemma Sx_eq (ω : Bits (Fin (rW u β t))) (ℓ : Fin (8 * t + 1)) :
    Sx u β t hq ω ℓ = diagonal fun y => sgnL (gfBit (u + β) hq)
      (seedEquiv (gfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ) (gfPhi (u + β) hq (wireBits u β y)) := by
  rw [Sx, reindex_apply, Equiv.symm_symm, signMat, submatrix_diagonal_equiv]
  rfl

lemma classical_evW (ℓ : Fin (8 * t + 1)) : ∀ g ∈ evW u β t hq ℓ, Circ.Classical g :=
  classical_evL hq _ _ _ _ _

lemma listOp_sgW (ℓ : Fin (8 * t + 1)) (k : Fin 2) :
    Circ.listOp (sgW u β t hq ℓ k) = mono id fun z => czPhase (enW u β t k)
      (hW u β t 0 (bit0 u β hq)) (Circ.listFn (evW u β t hq ℓ) z) := by
  have hcz : Circ.listOp [Gate.cz (enW u β t k) (hW u β t 0 (bit0 u β hq))] =
      mono id (czPhase (enW u β t k) (hW u β t 0 (bit0 u β hq))) := by
    simp only [Circ.listOp, Matrix.one_mul]
    rw [Gate.op_eq_mono _ rfl]
    rfl
  rw [sgW, Circ.listOp_append, Circ.listOp_append, hcz, ← Matrix.mul_assoc,
    Parity.listOp_conj_mono_id (classical_evW u β t hq ℓ)]

lemma sgn_bv (b : Bool) : sgn (bv b) = if b then -1 else 1 := by
  cases b <;> simp [sgn]

/-- **The phase of a sign gadget** on a state with written enables and clean registers. -/
lemma czPhase_evW (ℓ : Fin (8 * t + 1)) (k : Fin 2) (x : Bits (Pw u β t)) :
    czPhase (enW u β t k) (hW u β t 0 (bit0 u β hq))
        (Circ.listFn (evW u β t hq ℓ) (Sum.elim x (bgS u β t (x ∘ Sum.inl)))) =
      if enV (x ∘ Sum.inl) k then
        sgnL (gfBit (u + β) hq)
          (seedEquiv (gfPhi (u + β) hq) (8 * t) (2 * t) ((x ∘ Sum.inr) ∘ Sum.inl) ℓ)
          (gfPhi (u + β) hq (wireBits u β ((x ∘ Sum.inr) ∘ Sum.inr)))
      else 1 := by
  set z : Bits (Ww u β t) := Sum.elim x (bgS u β t (x ∘ Sum.inl)) with hz
  have hen : Circ.listFn (evW u β t hq ℓ) z (enW u β t k) = enV (x ∘ Sum.inl) k := by
    rw [evW, listFn_evL_of_not hq z _ (fun i b => by simp [hW, enW]) (fun j k' => by simp [cW, enW])]
    rfl
  have hbit := bv_evL_bit hq (hornerOK u β t ℓ) z (fun _ _ => rfl) (fun _ _ => rfl)
  have hA : (fun j => gfPhi (u + β) hq (z ∘ seedW u β t ℓ j)) =
      seedEquiv (gfPhi (u + β) hq) (8 * t) (2 * t) ((x ∘ Sum.inr) ∘ Sum.inl) ℓ := rfl
  have hX : z ∘ dataW u β t = wireBits u β ((x ∘ Sum.inr) ∘ Sum.inr) := rfl
  rw [hA, hX] at hbit
  unfold czPhase
  rw [hen]
  unfold sgnL
  rw [← evW] at hbit
  rw [← hbit, sgn_bv]
  cases enV (x ∘ Sum.inl) k
  · simp
  · simp only [Bool.true_and, if_true]
    rfl

lemma listOp_sgW_mul (ℓ : Fin (8 * t + 1)) (k : Fin 2) :
    Circ.listOp (sgW u β t hq ℓ k) * E1 u β t =
      E1 u β t * msBlk fun μ ω => if enV μ k then Sx u β t hq ω ℓ else 1 := by
  rw [listOp_sgW, E1, mono_id_mul_bemb]
  congr 1
  have : (fun μ ω => if enV μ k then Sx u β t hq ω ℓ else 1) = fun μ ω => diagonal fun y =>
      if enV μ k then sgnL (gfBit (u + β) hq) (seedEquiv (gfPhi (u + β) hq) (8 * t) (2 * t) ω ℓ)
        (gfPhi (u + β) hq (wireBits u β y)) else 1 := by
    funext μ ω
    split_ifs
    · exact Sx_eq u β t hq ω ℓ
    · exact diagonal_one.symm
  rw [this, msBlk_diagonal]
  congr 1
  funext x
  exact czPhase_evW u β t hq ℓ k x

/-- The operator of step `i` on the data, for modes `μ` and seed `ω`. -/
noncomputable def stepF (i : Fin (8 * t + 1)) (μ : Bits (Fin 2)) (ω : Bits (Fin (rW u β t))) :
    Op (Dw u β) :=
  (if enV μ 1 then Sx u β t hq ω (Fin.rev i) else 1) * (if enV μ 0 then Sx u β t hq ω i else 1)

lemma listOp_stepW_mul (i : Fin (8 * t + 1)) :
    Circ.listOp (stepW u β t hq i) * E1 u β t = E1 u β t * msBlk (stepF u β t hq i) := by
  rw [stepW, Circ.listOp_append, Matrix.mul_assoc, listOp_sgW_mul, ← Matrix.mul_assoc,
    listOp_sgW_mul, Matrix.mul_assoc, msBlk_mul]
  rfl

/-! ### The Walsh–Hadamard layers -/

/-- The Walsh–Hadamard matrix on the data wires. -/
noncomputable def Hx : Op (Dw u β) :=
  reindex (wireBits u β).symm (wireBits u β).symm (walshH (u + β))

lemma invSqrt2_pow (q : ℕ) : invSqrt2 ^ q = (((Real.sqrt (2 ^ q))⁻¹ : ℝ) : ℂ) := by
  have h : Real.sqrt (2 ^ q) = Real.sqrt 2 ^ q := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [h, invSqrt2]
  push_cast
  rw [inv_pow]

lemma listOp_hReg_dataP :
    Circ.listOp (Circ.hReg (dataP u β t)) = msBlk fun _ _ => Hx u β := by
  ext y y'
  rw [Circ.listOp_hReg (dataP_injective u β t), msBlk_apply]
  have hiff : (∀ v, (¬∃ i, dataP u β t i = v) → y v = y' v) ↔
      (y ∘ Sum.inl = y' ∘ Sum.inl ∧ (y ∘ Sum.inr) ∘ Sum.inl = (y' ∘ Sum.inr) ∘ Sum.inl) := by
    constructor
    · intro h
      refine ⟨funext fun k => h (Sum.inl k) ?_, funext fun s => h (Sum.inr (Sum.inl s)) ?_⟩
      · rintro ⟨i, hi⟩
        cases hi
      · rintro ⟨i, hi⟩
        simp [dataP] at hi
    · rintro ⟨h1, h2⟩ v hv
      rcases v with k | s | d
      · exact congrFun h1 k
      · exact congrFun h2 s
      · exact absurd ⟨finSumFinEquiv d, by simp [dataP]⟩ hv
  by_cases h : y ∘ Sum.inl = y' ∘ Sum.inl ∧ (y ∘ Sum.inr) ∘ Sum.inl = (y' ∘ Sum.inr) ∘ Sum.inl
  · rw [if_pos (hiff.2 h), if_pos h, Hx, reindex_apply, Equiv.symm_symm, submatrix_apply, walshH,
      Matrix.smul_apply, walshW, of_apply, invSqrt2_pow, smul_eq_mul]
    rfl
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

lemma listOp_hReg_mul :
    Circ.listOp (Circ.hReg (dataW u β t)) * E1 u β t = E1 u β t * msBlk fun _ _ => Hx u β := by
  have e : Circ.hReg (dataW u β t) = (Circ.hReg (dataP u β t)).map (Gate.map Sum.inl) :=
    (ResLayoutG.hReg_map _ _).symm
  rw [e, Circ.listOp_map Sum.inl_injective, E1, liftOp_inl_mul_bemb_dep, listOp_hReg_dataP]
  intro y y' hne
  rw [Circ.listOp_hReg (dataP_injective u β t)] at hne
  split_ifs at hne with h
  · have : y ∘ Sum.inl = y' ∘ Sum.inl := funext fun k => h (Sum.inl k) (by rintro ⟨i, hi⟩; cases hi)
    rw [this]
  · exact absurd rfl hne

/-! ### The body -/

lemma listOp_bodyW_mul :
    Circ.listOp (bodyW u β t hq) * E1 u β t = E1 u β t * msBlk fun μ ω =>
      zig (Hx u β) ((List.finRange (8 * t + 1)).map fun i => stepF u β t hq i μ ω) := by
  rw [bodyW, listOp_zigC_mul (listOp_hReg_mul u β t) (stepW u β t hq)
    (fun i => msBlk (stepF u β t hq i)) (listOp_stepW_mul u β t hq)]
  rw [show (List.finRange (8 * t + 1)).map (fun i => msBlk (stepF u β t hq i)) =
    ((List.finRange (8 * t + 1)).map (stepF u β t hq)).map msBlk by rw [List.map_map]; rfl,
    zig_msBlk]
  simp only [List.map_map]
  rfl

/-! ### The blocks -/

lemma reindexHom_zig {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (h : Matrix m m ℂ) (l : List (Matrix m m ℂ)) :
    reindex e e (zig h l) = zig (reindex e e h) (l.map (reindex e e)) := by
  have := map_zig (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom h l
  simpa [Matrix.coe_reindexAlgEquiv] using this

lemma walshUB_eq_zig (ω : Bits (Fin (rW u β t))) :
    walshUB u β hq t ω = zig (Hx u β) (List.ofFn fun i => Sx u β t hq ω i) := by
  rw [walshUB, walshWord, seedWord, word_eq_zig, reindexHom_zig, List.map_ofFn]
  rfl

lemma walshUB_conjTranspose_eq_zig (ω : Bits (Fin (rW u β t))) :
    (walshUB u β hq t ω)ᴴ = zig (Hx u β) (List.ofFn fun i => Sx u β t hq ω (Fin.rev i)) := by
  rw [walshUB, conjTranspose_reindex, walshWord, seedWord, word_conjTranspose, reindexHom_zig,
    List.map_ofFn]
  rfl

lemma Hx_pow_even (k : ℕ) : Hx u β ^ (2 * k) = 1 := by
  rw [Hx, ← Matrix.coe_reindexAlgEquiv ℂ ℂ, ← map_pow, walshH_pow_even, map_one]

/-- **The blocks of the body**: the word, its adjoint, or the identity. -/
lemma zig_stepF (μ : Bits (Fin 2)) (ω : Bits (Fin (rW u β t))) :
    zig (Hx u β) ((List.finRange (8 * t + 1)).map fun i => stepF u β t hq i μ ω) =
      modeOp (walshUB u β hq t ω) μ := by
  rw [← List.ofFn_eq_map]
  unfold stepF modeOp
  by_cases hf : μ 0 = true ∧ μ 1 = false
  · have h0 : enV μ 0 = true := by simp [enV, hf.1, hf.2]
    have h1 : enV μ 1 = false := by simp [enV, hf.1, hf.2]
    rw [if_pos hf, walshUB_eq_zig]
    simp only [h0, h1, if_true, Bool.false_eq_true, if_false, Matrix.one_mul]
  · by_cases ha : μ 0 = false ∧ μ 1 = true
    · have h0 : enV μ 0 = false := by simp [enV, ha.1, ha.2]
      have h1 : enV μ 1 = true := by simp [enV, ha.1, ha.2]
      rw [if_neg hf, if_pos ha, walshUB_conjTranspose_eq_zig]
      simp only [h0, h1, if_true, Bool.false_eq_true, if_false, Matrix.mul_one]
    · have h0 : enV μ 0 = false := by
        simp only [enV, if_true]
        cases h0' : μ 0 <;> cases h1' : μ 1 <;> simp_all
      have h1 : enV μ 1 = false := by
        simp only [enV, show (1 : Fin 2) ≠ 0 by decide, if_false]
        cases h0' : μ 0 <;> cases h1' : μ 1 <;> simp_all
      rw [if_neg hf, if_neg ha]
      simp only [h0, h1, Bool.false_eq_true, if_false, Matrix.mul_one]
      rw [List.ofFn_const, zig_replicate_one, show 8 * t = 2 * (4 * t) by ring, Hx_pow_even]

/-! ### The coherent circuit -/

/-- **The coherent circuit acts as the selection with modes of the word (A4)** on clean
scratch. -/
theorem listOp_fullW_mul :
    Circ.listOp (fullW u β t hq) * cleanEmb (Pw u β t) (Sw u β t) =
      cleanEmb (Pw u β t) (Sw u β t) * modeSelect (walshUB u β hq t) := by
  rw [fullW, Circ.listOp_append, Circ.listOp_append, Matrix.mul_assoc, Matrix.mul_assoc,
    listOp_encW_mul, listOp_bodyW_mul, ← Matrix.mul_assoc, listOp_encW_rev_mul,
    modeSelect_eq_msBlk]
  congr 2
  funext μ ω
  exact zig_stepF u β t hq μ ω

end WG

end Walsh

end Graded
