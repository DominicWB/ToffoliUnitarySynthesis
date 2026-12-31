import GradedSynthesis.Closures.PaperForms.RandomSigns
import GradedSynthesis.Closures.Elementary.BalancingCommon
import GradedSynthesis.Level.RtFin

/-!
# Implementation of the change of basis (Lemma A.1)

Let `d = 2^l` with `l ≥ 4095`, `n_d = l + 1`, `z = 2^q` with `z ≤ d`, and `t = 2 n_d`. The change of
basis of Eq. (A4) is `Q = S_{8t} H S_{8t-1} H ⋯ H S_0` with `8t = 16 n_d`.

* `randomBits l q = (8t + 1) 2t q`: the number of random bits.
* `basisWord l hq ω`: the matrix `Q` for the string `ω` of random bits, on `q` qubits. This is the
  random matrix of Lemma A.2 (`Walsh.basisMoment`) and of Lemma A.3.
* `sign l hq ω i ξ`: the sign bit at position `ξ` of the layer `S_i`.
* `coherent_gates`: the gate list, with the random bits in a register.
* `basis_circuit`: **Lemma A.1.**
-/

open Matrix

namespace Graded.Paper.BasisCircuit

open Walsh RandomSigns

/-! ### The change of basis and its signs -/

/-- The number `(8t + 1) 2t q` of random bits, with `t = 2 n_d`: `2t` coefficients of `q` bits for
each of the `8t + 1` layers. -/
abbrev randomBits (l q : ℕ) : ℕ := seedLen (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) q

/-- **The change of basis `Q` of Eq. (A4)** for the string `ω` of random bits, with
`t = 2 n_d = 2 (l + 1)`. -/
noncomputable abbrev basisWord (l : ℕ) {q : ℕ} (hq : q ≠ 0) (ω : Bits (Fin (randomBits l q))) :
    Op (Fin q) :=
  walshWord q hq (2 * (l + 1)) ω

/-- The sign bit at position `ξ` of the layer `S_i`, `0 ≤ i ≤ 16 n_d`: one fixed bit of
`f_i(ξ)`, where `f_i` is the polynomial of layer `i` over the field with `2^q` elements. -/
noncomputable def sign (l : ℕ) {q : ℕ} (hq : q ≠ 0) (ω : Bits (Fin (randomBits l q)))
    (i : Fin (16 * (l + 1) + 1)) (ξ : Bits (Fin q)) : Bool :=
  seedSign (gfPhi q hq) (gfBit q hq) (8 * (2 * (l + 1))) (2 * (2 * (l + 1))) ω
    (Fin.cast (by omega) i) ξ

/-- `Q` is the alternating product of Eq. (A4) with `16 n_d` Walsh–Hadamard transforms and the
signs `sign`. -/
theorem basisWord_eq (l : ℕ) {q : ℕ} (hq : q ≠ 0) (ω : Bits (Fin (randomBits l q))) :
    basisWord l hq ω = alternatingWHT q (16 * (l + 1)) (sign l hq ω) := by
  unfold basisWord walshWord seedWord
  rw [word_eq_alternatingWHT, alternatingWHT_cast (show 8 * (2 * (l + 1)) = 16 * (l + 1) by ring)]
  rfl

/-! ### The gate list -/

/-- The rewriting of a gate list in the elementary gates is the list of the rewritten gates. -/
lemma legal_ofList {ι : Type*} [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.legal (Circ.ofList gs) = Circ.ofList (gs.flatMap Gate.legal) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons, Circ.ofList_append, ← ih]; rfl

/-- `true` for a Hadamard gate on a wire of `D`, where the wires are two mode qubits, the
register of `r` random bits, the data `D` and the temporary qubits. -/
def isDataH {r : ℕ} {D T : Type} : Gate ((Fin 2 ⊕ (Fin r ⊕ D)) ⊕ T) → Bool
  | .h (.inl (.inr (.inr _))) => true
  | _ => false

section Count

variable (u β t : ℕ) (hq : u + β ≠ 0)

/-- The number of Hadamard gates on the data after the rewriting in the elementary gates. -/
def dataH (gs : List (Gate (WG.Ww u β t))) : ℕ :=
  (gs.flatMap Gate.legal).countP (isDataH (D := Fin u ⊕ Fin β) (T := WG.Sw u β t))

variable {u β t}

lemma dataH_append (gs hs : List (Gate (WG.Ww u β t))) :
    dataH u β t (gs ++ hs) = dataH u β t gs + dataH u β t hs := by
  simp [dataH, List.flatMap_append, List.countP_append]

lemma dataH_classical {gs : List (Gate (WG.Ww u β t))} (h : ∀ g ∈ gs, Circ.Classical g) :
    dataH u β t gs = 0 := by
  unfold dataH
  rw [List.countP_eq_zero]
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  have hc := h g hg
  cases g <;> simp only [Circ.Classical] at hc
  · simp only [Gate.legal, List.mem_singleton] at hg'
    subst hg'
    simp [isDataH]
  · simp only [Gate.legal] at hg'
    split_ifs at hg' <;> simp_all [isDataH]
  · simp only [Gate.legal] at hg'
    split_ifs at hg' <;> simp_all [isDataH]

lemma dataH_zigC {hs : List (Gate (WG.Ww u β t))} :
    ∀ gs : List (List (Gate (WG.Ww u β t))), (∀ g ∈ gs, dataH u β t g = 0) →
      dataH u β t (zigC hs gs) = (gs.length - 1) * dataH u β t hs
  | [], _ => by simp [zigC, dataH]
  | [g], h => by simpa [zigC] using h g (by simp)
  | g :: g' :: l, h => by
    have ih := dataH_zigC (hs := hs) (g' :: l) fun g'' hg'' => h g'' (List.mem_cons_of_mem _ hg'')
    rw [zigC, dataH_append, dataH_append, h g List.mem_cons_self, ih]
    simp only [List.length_cons, Nat.add_sub_cancel]
    ring

lemma dataH_hReg : dataH u β t (Circ.hReg (WG.dataW u β t)) = u + β := by
  have h1 : (Circ.hReg (WG.dataW u β t)).flatMap Gate.legal = Circ.hReg (WG.dataW u β t) := by
    rw [List.flatMap_congr (g := fun g => [g]), List.flatMap_singleton']
    intro g hg
    obtain ⟨i, rfl⟩ := WG.mem_hReg hg
    rfl
  have h2 : ∀ g ∈ Circ.hReg (WG.dataW u β t),
      isDataH (D := Fin u ⊕ Fin β) (T := WG.Sw u β t) g = true := by
    intro g hg
    obtain ⟨i, rfl⟩ := WG.mem_hReg hg
    rfl
  rw [dataH, h1, List.countP_eq_length.2 h2, WG.length_hReg]

lemma dataH_sgW (i : Fin (8 * t + 1)) (k : Fin 2) : dataH u β t (WG.sgW u β t hq i k) = 0 := by
  rw [WG.sgW, dataH_append, dataH_append, dataH_classical (WG.classical_evW u β t hq i),
    dataH_classical fun g hg => WG.classical_evW u β t hq i g (List.mem_reverse.1 hg)]
  simp only [dataH, List.flatMap_cons, List.flatMap_nil, List.append_nil, Gate.legal]
  split_ifs <;> rfl

/-- The coherent gate list applies exactly `8t` Walsh–Hadamard transforms to the data. -/
lemma dataH_fullW : dataH u β t (WG.fullW u β t hq) = 8 * t * (u + β) := by
  rw [WG.fullW, dataH_append, dataH_append, dataH_classical (WG.encW_classical u β t),
    dataH_classical fun g hg => WG.encW_classical u β t g (List.mem_reverse.1 hg), WG.bodyW,
    dataH_zigC, dataH_hReg]
  · simp
  · intro g hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    rw [WG.stepW, dataH_append, dataH_sgW, dataH_sgW]

end Count

/-- **The circuit with the random bits in a register.** One elementary gate list on two mode
qubits, the register of random bits, the `q` data qubits and `(6t + 1) q + 2` temporary qubits
applies the word of Eq. (A4) in the forward mode, its adjoint in the adjoint mode and the identity
in the two disabled modes. It applies `8t` Walsh–Hadamard transforms to the data, i.e. exactly
`8t q` Hadamard gates. -/
theorem coherent_gates {q : ℕ} (hq : q ≠ 0) (t : ℕ) :
    ∃ gs : List (Gate ((Fin 2 ⊕ (Fin (seedLen (8 * t) (2 * t) q) ⊕ Fin q)) ⊕
        Fin ((6 * t + 1) * q + 2))),
      (Circ.ofList gs).Elem ∧
      Implements (Circ.ofList gs) (cleanEmb _ _) (modeSelect (walshWord q hq t)) ∧
      gs.length ≤ 3 * WG.opW t q ∧ gs.countP isDataH = 8 * t * q := by
  obtain ⟨u, rfl⟩ : ∃ u, q = u + 1 := ⟨q - 1, by omega⟩
  let eT : WG.Sw u 1 t ≃ Fin ((6 * t + 1) * (u + 1) + 2) :=
    Fintype.equivFinOfCardEq (WG.card_Sw u 1 t)
  let eD : Fin u ⊕ Fin 1 ≃ Fin (u + 1) := finSumFinEquiv
  let eP := Equiv.sumCongr (Equiv.refl (Fin 2))
    (Equiv.sumCongr (Equiv.refl (Fin (seedLen (8 * t) (2 * t) (u + 1)))) eD)
  let f : Gate (WG.Ww u 1 t) → Gate _ := fun g => (g.map (Sum.map id eT)).map (Sum.map eP id)
  have hc : ((Circ.legal (Circ.ofList (WG.fullW u 1 t hq))).map (Sum.map id eT)).map
      (Sum.map eP id) = Circ.ofList (((WG.fullW u 1 t hq).flatMap Gate.legal).map f) := by
    rw [legal_ofList, Circ.map_ofList, Circ.map_ofList, List.map_map]
    rfl
  have hw : (fun ω => liftOp eD (walshUB u 1 hq t ω)) = walshWord (u + 1) hq t := by
    funext ω
    ext x y
    have ha : AgreeOff eD x y := fun k hk => absurd ⟨eD.symm k, by simp⟩ hk
    rw [liftOp_apply eD.injective, if_pos ha]
    show walshWord (u + 1) hq t ω (wireBits u 1 (x ∘ eD)) (wireBits u 1 (y ∘ eD)) = _
    have h : ∀ x : Bits (Fin (u + 1)), wireBits u 1 (x ∘ eD) = x := fun x => by
      funext k
      simp [wireBits, eD, Equiv.arrowCongr]
    rw [h, h]
  refine ⟨((WG.fullW u 1 t hq).flatMap Gate.legal).map f, ?_, ?_, ?_, ?_⟩
  · rw [← hc]
    exact ((Circ.elem_legal (Circ.noT_ofList (WG.fullW_noT u 1 t hq))).map
      (Sum.map_injective.2 ⟨Function.injective_id, eT.injective⟩)).map
      (Sum.map_injective.2 ⟨eP.injective, Function.injective_id⟩)
  · rw [← hc, ← hw]
    have h1 := Batch.implements_mapT (Circ.implements_legal
      (implements_of_recs (Circ.recs_ofList _) (WG.listOp_fullW_mul u 1 t hq))) eT.injective
    have h2 := Level.RtSel.implements_mapP eP h1
    rw [Level.RtSel.liftOp_modeSelect] at h2
    exact h2
  · have h1 := Circ.opCount_legal_le (Circ.ofList (WG.fullW u 1 t hq))
    rw [legal_ofList, Circ.opCount_ofList, Circ.opCount_ofList] at h1
    rw [List.length_map]
    exact h1.trans (Nat.mul_le_mul_left 3 (WG.length_fullW u 1 t hq))
  · rw [List.countP_map, ← dataH_fullW hq, dataH]
    refine congrArg (fun p => List.countP p _) (funext fun g => ?_)
    rcases g with ((_ | _ | _) | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

/-! ### Lemma A.1 -/

/-- **Lemma A.1 (implementation of the change of basis).** Let `d = 2^l` with `l ≥ 4095` and
`z = 2^q` with `1 < z ≤ d`, as in Lemma 5.2, and put `n_d = l + 1` and `t = 2 n_d`. For a uniform
string `ω` of random bits let `Q` be the matrix `basisWord l hq ω`. Then:

* the string has at most `68 n_d³` bits;
* `Q = S_{8t} H S_{8t-1} H ⋯ H S_0` with `8t = 16 n_d` Walsh–Hadamard transforms `H` and the
  diagonal matrices of signs `S_i = diag ((-1)^{sign ω i ξ})`, Eq. (A4);
* the layers `S_0, …, S_{8t}` are independent;
* in every layer the signs are `2t`-wise independent: at any collection `X` of at most `2t`
  distinct positions each pattern `p` of signs has probability `(1/2)^{|X|}`, i.e. these signs are
  independent and uniform;
* one circuit, the same for every `ω`, implements `Q` with the random bits in a register, for
  arbitrary states of the register and of the data. It has at most `4096 n_d⁴` elementary gates and
  at most `n_d³` clean temporary qubits, which it returns to `|0⟩`, and it applies `16 n_d`
  Walsh–Hadamard transforms to the `q` data qubits, i.e. `16 n_d q` Hadamard gates;
* all entries of `Q` are integer multiples of `z^{-8 n_d}`. -/
theorem basis_circuit {l q : ℕ} (hl : 4095 ≤ l) (hq : q ≠ 0) (hql : q ≤ l) :
    randomBits l q ≤ 68 * (l + 1) ^ 3 ∧
    (∀ ω, basisWord l hq ω = alternatingWHT q (16 * (l + 1)) (sign l hq ω)) ∧
    ((bitsLaw (randomBits l q)).Indep fun i ω => sign l hq ω i) ∧
    (∀ (i : Fin (16 * (l + 1) + 1)) (X : Finset (Bits (Fin q))), X.card ≤ 2 * (2 * (l + 1)) →
      ∀ p : Bits (Fin q) → Bool,
        (bitsLaw (randomBits l q)).P {ω | ∀ ξ ∈ X, sign l hq ω i ξ = p ξ} = (1 / 2) ^ X.card) ∧
    (∃ (T : ℕ) (gs : List (Gate ((Fin 2 ⊕ (Fin (randomBits l q) ⊕ Fin q)) ⊕ Fin T))),
      (Circ.ofList gs).Elem ∧
      Implements (Circ.ofList gs) (cleanEmb _ (Fin T)) (modeSelect (basisWord l hq)) ∧
      gs.length ≤ 4096 * (l + 1) ^ 4 ∧ T ≤ (l + 1) ^ 3 ∧
      gs.countP isDataH = 16 * (l + 1) * q) ∧
    ∀ ω x y, ∃ c : ℤ, basisWord l hq ω x y = c * (((2 : ℂ) ^ q) ^ (8 * (l + 1)))⁻¹ := by
  refine ⟨seedLen_le (by omega), basisWord_eq l hq, ?_, fun i X hX p => ?_, ?_, fun ω x y => ?_⟩
  · have key : ∀ {N M : ℕ} (h : M = N) (Y : Fin (N + 1) → Bits (Fin (randomBits l q)) →
        Bits (Fin q) → Bool), (bitsLaw (randomBits l q)).Indep Y →
        (bitsLaw (randomBits l q)).Indep fun i : Fin (M + 1) => Y (Fin.cast (by omega) i) := by
      intro N M h Y hY
      subst h
      exact hY
    exact key (show 16 * (l + 1) = 8 * (2 * (l + 1)) by ring) _ (seed_indep _ _ _ _)
  · exact seed_pattern _ _ (gfBit_basis_zero hq) _ (by omega) _ X hX p
  · obtain ⟨gs, h1, h2, h3, h4⟩ := coherent_gates hq (2 * (l + 1))
    refine ⟨_, gs, h1, h2, h3.trans (Round.coherent_ops_le (by omega) (by omega)), ?_, ?_⟩
    · set n := l + 1
      have hn : 4096 ≤ n := by omega
      have hq' : q ≤ n := by omega
      have h5 : (6 * (2 * n) + 1) * q + 2 ≤ 13 * (n * n) := by nlinarith
      have h6 : 13 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
      have e3 : n ^ 3 = n * (n * n) := by ring
      omega
    · rw [h4]
      ring
  · obtain ⟨c, hc⟩ := walshWord_dyadic hq (2 * (l + 1)) ω x y
    refine ⟨c, ?_⟩
    have e : 4 * (2 * (l + 1)) * q = q * (8 * (l + 1)) := by ring
    exact hc.trans (by rw [e, pow_mul, div_eq_mul_inv])

end Graded.Paper.BasisCircuit
