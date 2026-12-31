import GradedSynthesis.Walsh.FieldCirc
import GradedSynthesis.Parity.Frame
import GradedSynthesis.Prog.Select
import GradedSynthesis.Phys.Compose
import GradedSynthesis.Semantics.Registers
import GradedSynthesis.Endpoint.Statements

/-!
# The coherent circuit of the word (A4) (Lemma A.1 and Appendix D)

`word φ lam N a = S_N H S_{N-1} H ⋯ H S_0` (`Walsh.word`) is an alternating product
(`zig`, `word_eq_zig`). Its adjoint is the alternating product of the reversed layers
(`star_zig`).

On the persistent wires `Fin 2 ⊕ (Fin r ⊕ D)` (two mode bits, the seed, the data) the selections
used here are block diagonal in the mode and the seed (`msBlk`): products and alternating products
are computed blockwise (`msBlk_mul`, `zig_msBlk`), and the selection with modes is
`msBlk (fun μ ω => modeOp (W ω) μ)` (`modeSelect_eq_msBlk`).
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Walsh

/-! ### Alternating products -/

section Zig

variable {α : Type*} [Monoid α]

/-- **The alternating product** `zig h [c₀, c₁, …, c_N] = c_N h ⋯ h c₁ h c₀`. -/
def zig (h : α) : List α → α
  | [] => 1
  | [c] => c
  | c :: d :: l => zig h (d :: l) * h * c

lemma zig_append_singleton (h : α) : ∀ (l : List α), l ≠ [] → ∀ c,
    zig h (l ++ [c]) = c * h * zig h l
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => rfl
  | d :: e :: l, _, c => by
    show zig h ((e :: l) ++ [c]) * h * d = c * h * (zig h (e :: l) * h * d)
    rw [zig_append_singleton h (e :: l) (List.cons_ne_nil _ _) c]
    simp only [mul_assoc]

lemma map_zig {β : Type*} [Monoid β] (f : α →* β) (h : α) :
    ∀ l : List α, f (zig h l) = zig (f h) (l.map f)
  | [] => map_one f
  | [_] => rfl
  | c :: d :: l => by
    simp only [zig, List.map_cons, map_mul]
    rw [← List.map_cons, map_zig f h (d :: l)]

lemma zig_replicate_one (h : α) : ∀ n : ℕ, zig h (List.replicate (n + 1) (1 : α)) = h ^ n
  | 0 => (pow_zero h).symm
  | n + 1 => by
    show zig h (List.replicate (n + 1) 1) * h * 1 = h ^ (n + 1)
    rw [zig_replicate_one h n, mul_one, pow_succ]

lemma star_zig [StarMul α] (h : α) (hh : star h = h) :
    ∀ l : List α, star (zig h l) = zig h (l.map star).reverse
  | [] => star_one α
  | [_] => rfl
  | c :: d :: l => by
    show star (zig h (d :: l) * h * c) = _
    rw [List.map_cons, List.reverse_cons, zig_append_singleton h _ (by simp) (star c),
      ← star_zig h hh (d :: l), star_mul, star_mul, hh, mul_assoc]

lemma List.reverse_ofFn' {β : Type*} {n : ℕ} (f : Fin n → β) :
    (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    simp only [List.length_reverse, List.length_ofFn] at h1
    omega

end Zig

/-! ### The word as an alternating product -/

section Word

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

lemma word_eq_zig (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} :
    ∀ (N : ℕ) (a : Fin (N + 1) → Fin m → K),
      word φ lam N a = zig (walshH q) (List.ofFn fun i => signMat φ lam (a i))
  | 0, a => by simp [word, zig]
  | N + 1, a => by
    rw [word, List.ofFn_succ', List.concat_eq_append,
      zig_append_singleton _ _ (by simp), word_eq_zig φ lam N]
    rfl

lemma star_sgn (a : ZMod 2) : star (sgn a) = sgn a := by
  unfold sgn
  split_ifs <;> simp

lemma walshW_conjTranspose (q : ℕ) : (walshW q)ᴴ = walshW q := by
  ext x y
  simp only [conjTranspose_apply, walshW, of_apply]
  rw [show zdot y x = zdot x y by unfold zdot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
  exact star_sgn _

lemma walshH_conjTranspose (q : ℕ) : (walshH q)ᴴ = walshH q := by
  rw [walshH, conjTranspose_smul, walshW_conjTranspose]
  congr 1
  simp [Complex.conj_ofReal]

lemma walshH_mul_self (q : ℕ) : walshH q * walshH q = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff).1 (walshH_mem_unitary q)
  rwa [star_eq_conjTranspose, walshH_conjTranspose] at h

lemma walshH_pow_even (q k : ℕ) : walshH q ^ (2 * k) = 1 := by
  rw [pow_mul, sq, walshH_mul_self, one_pow]

lemma signMat_conjTranspose (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (a : Fin m → K) :
    (signMat φ lam a)ᴴ = signMat φ lam a := by
  rw [signMat, diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply, sgnL]
  exact star_sgn _

/-- **The adjoint word** is the alternating product of the reversed layers. -/
lemma word_conjTranspose (φ : Bits (Fin q) ≃ K) (lam : K →+ ZMod 2) {m : ℕ} (N : ℕ)
    (a : Fin (N + 1) → Fin m → K) :
    (word φ lam N a)ᴴ = zig (walshH q) (List.ofFn fun i => signMat φ lam (a (Fin.rev i))) := by
  rw [word_eq_zig, ← star_eq_conjTranspose, star_zig _ (walshH_conjTranspose q), List.map_ofFn,
    List.reverse_ofFn']
  congr 1
  congr 1
  funext i
  exact signMat_conjTranspose φ lam _

end Word

/-! ### Block-diagonal operators -/

section Blk

variable {r : ℕ} {D : Type} [Fintype D] [DecidableEq D]

/-- **The operator acting as `F μ ω` on the data** for modes `μ` and seed `ω`. -/
noncomputable def msBlk (F : Bits (Fin 2) → Bits (Fin r) → Op D) : Op (Fin 2 ⊕ (Fin r ⊕ D)) :=
  selectOp (L := 2) fun μ => selectOp fun ω => F μ ω

lemma msBlk_mul (F G : Bits (Fin 2) → Bits (Fin r) → Op D) :
    msBlk F * msBlk G = msBlk fun μ ω => F μ ω * G μ ω := by
  unfold msBlk
  rw [selectOp_mul]
  congr 1
  funext μ
  rw [selectOp_mul]

lemma msBlk_one : msBlk (fun _ _ => (1 : Op D)) = (1 : Op (Fin 2 ⊕ (Fin r ⊕ D))) := by
  unfold msBlk
  simp only [selectOp_one]

lemma msBlk_apply (F : Bits (Fin 2) → Bits (Fin r) → Op D) (x x' : Bits (Fin 2 ⊕ (Fin r ⊕ D))) :
    msBlk F x x' =
      if x ∘ Sum.inl = x' ∘ Sum.inl ∧ (x ∘ Sum.inr) ∘ Sum.inl = (x' ∘ Sum.inr) ∘ Sum.inl then
        F (x ∘ Sum.inl) ((x ∘ Sum.inr) ∘ Sum.inl) ((x ∘ Sum.inr) ∘ Sum.inr)
          ((x' ∘ Sum.inr) ∘ Sum.inr)
      else 0 := by
  simp only [msBlk, selectOp, of_apply]
  by_cases h1 : x ∘ Sum.inl = x' ∘ Sum.inl
  · by_cases h2 : (x ∘ Sum.inr) ∘ Sum.inl = (x' ∘ Sum.inr) ∘ Sum.inl
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

/-- Alternating products of block-diagonal operators are computed blockwise. -/
lemma zig_msBlk (H : Op D) : ∀ l : List (Bits (Fin 2) → Bits (Fin r) → Op D),
    zig (msBlk fun _ _ => H) (l.map msBlk) = msBlk fun μ ω => zig H (l.map fun F => F μ ω)
  | [] => msBlk_one.symm
  | [_] => rfl
  | F :: G :: l => by
    simp only [List.map_cons, zig]
    rw [← List.map_cons, zig_msBlk H (G :: l), msBlk_mul, msBlk_mul]
    rfl

/-- **The selection with modes is block diagonal.** -/
lemma modeSelect_eq_msBlk (W : Bits (Fin r) → Op D) :
    modeSelect W = msBlk fun μ ω => modeOp (W ω) μ := by
  unfold modeSelect msBlk
  congr 1
  funext μ
  show modeOp (selectOp W) μ = selectOp fun ω => modeOp (W ω) μ
  unfold modeOp
  split_ifs
  · rfl
  · exact selectOp_conjTranspose' W
  · exact selectOp_one.symm

/-- **Diagonal block-diagonal operators.** -/
lemma msBlk_diagonal (d : Bits (Fin 2) → Bits (Fin r) → Bits D → ℂ) :
    (msBlk fun μ ω => diagonal (d μ ω)) =
      diagonal fun x => d (x ∘ Sum.inl) ((x ∘ Sum.inr) ∘ Sum.inl) ((x ∘ Sum.inr) ∘ Sum.inr) := by
  ext x x'
  rw [msBlk_apply, diagonal_apply, diagonal_apply]
  by_cases hx : x = x'
  · subst hx
    simp
  · rw [if_neg hx]
    split_ifs with h h'
    · exfalso
      apply hx
      funext v
      rcases v with v | v | v
      · exact congrFun h.1 v
      · exact congrFun h.2 v
      · exact congrFun h' v
    · rfl
    · rfl

end Blk

end Walsh

end Graded
