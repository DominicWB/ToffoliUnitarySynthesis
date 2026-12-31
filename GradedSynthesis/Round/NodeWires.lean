import GradedSynthesis.Round.FinCore

/-!
# Lemma 5.2 on the node wires

Lemma 5.2 (`BalancingStatement`) gives seeded words on `u + β` qubits: `u` block bits, then `β`
child bits. Relabelling these qubits as the block wires `FW` and the child data wires `DW h` of
the node at height `h + 1` (`eW`, a relabelling of wires, which costs nothing in a circuit) gives
words on the actual node wires, whose bases are `toIx` of the relabelled words
(`toIx_liftOp_eW`). The cells of these bases are the qubit cells of Lemma 5.2 up to the child
relabelling (`blkOf_reindex_phiW`), so the tests (92)–(93) transport with `normB_reindex` and
`fnorm_reindex` (`relOK_prob`).

* `balFamily hB`: the seed family of Lemma 5.2 on the node wires (the identity word outside the
  range of heights);
* `seedProb_balFamily`: independent seed pairs of this family pass (92)–(93) with probability at
  least `1/2` for `l ≥ 4095`, each `h < kk l + 1` and each target, hence (`relSupply_of_prob`, `absSupply_of_rel`) the family supplies
  seed pairs passing the compiler's tests (`absSupply_balFamily`);
* `fixedAccuracy_of_balancing_finite`: Lemma 5.2 and the selection for the finite core of this
  family, with its own constant, give `FixedAccuracyStatement`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Round

open Prog Logical Sec5 Depth Precision

variable {l : ℕ}

/-! ### The wires of a node -/

section Wires

lemma card_DW_L (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Fintype.card (DW (bexp l) (hcL l) (jcL l) h) = bB l h := by
  have h1 : Fintype.card (Bits (DW (bexp l) (hcL l) (jcL l) h)) =
      Fintype.card (Ix (shp l) h) :=
    Fintype.card_congr (encI (enc0L l) (encBL hl) h)
  rw [card_Ix_bits hl hh, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at h1
  exact Nat.pow_right_injective (le_refl 2) h1

/-- The block bits of Lemma 5.2 as the block wires of the node at height `h + 1`, by the
explicit ranking of the block wires. -/
def eU (hl : 4095 ≤ l) (h : ℕ) : Fin (uB l h) ≃ FW (hcL l h) (jcL l h) :=
  (Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hc_add_jc hl]))).symm

/-- The child bits of Lemma 5.2 as the child data wires, by the explicit ranking of the data
wires. -/
def eD (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Fin (bB l h) ≃ DW (bexp l) (hcL l) (jcL l) h :=
  (Rk.eqvOfCard (Rk.card_eq_fintypeCard.trans (card_DW_L hl hh))).symm

/-- **The qubits of Lemma 5.2 as the wires of the node at height `h + 1`**: block wires, then
child data wires. -/
noncomputable def eW (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Fin (uB l h) ⊕ Fin (bB l h) ≃ DW (bexp l) (hcL l) (jcL l) (h + 1) :=
  Equiv.sumCongr (eU hl h) (eD hl hh)

/-- The child index read on the child bits. -/
noncomputable def phiC (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Ix (shp l) h ≃ Bits (Fin (bB l h)) :=
  (encI (enc0L l) (encBL hl) h).symm.trans (Equiv.arrowCongr (eD hl hh).symm (Equiv.refl Bool))

/-- The node index read on the qubits of Lemma 5.2. -/
noncomputable def phiW (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) :
    Ix (shp l) (h + 1) ≃ Bits (Fin (uB l h) ⊕ Fin (bB l h)) :=
  (encI (enc0L l) (encBL hl) (h + 1)).symm.trans
    (Equiv.arrowCongr (eW hl hh).symm (Equiv.refl Bool))

/-- The value of the block bits for a block index. -/
noncomputable def iotaB (hl : 4095 ≤ l) (h : ℕ) (i : Fin ((shp l).R h)) : Bits (Fin (uB l h)) :=
  (encBL hl h).symm i ∘ eU hl h

lemma phiW_apply (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) (i : Fin ((shp l).R h))
    (x : Ix (shp l) h) : phiW hl hh (i, x) = Sum.elim (iotaB hl h i) (phiC hl hh x) := by
  funext w
  cases w <;> rfl

/-- **`toIx` of a relabelled word is the word reindexed by `phiW`.** -/
lemma toIx_liftOp_eW (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1)
    (M : Op (Fin (uB l h) ⊕ Fin (bB l h))) :
    toIx (enc0L l) (encBL hl) (h + 1) (liftOp (eW hl hh) M) =
      Matrix.reindex (phiW hl hh).symm (phiW hl hh).symm M := by
  ext a b
  rw [toIx_apply, liftOp_equiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- **The cells of the node index are the qubit cells of Lemma 5.2**, up to the child
relabelling. -/
lemma blkOf_reindex_phiW (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1)
    (M : Op (Fin (uB l h) ⊕ Fin (bB l h))) (c : Cell (shp l) h) :
    blkOf (Matrix.reindex (phiW hl hh).symm (phiW hl hh).symm M) c =
      Matrix.reindex (phiC hl hh).symm (phiC hl hh).symm
        (cell M (iotaB hl h c.1) (iotaB hl h c.2)) := by
  ext x y
  simp only [blkOf_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, cell,
    Matrix.of_apply]
  rw [phiW_apply, phiW_apply]

end Wires

/-! ### Transport of (92)–(93) -/

section Transport

/-- The conditions of Lemma 5.2 at the node of height `h + 1`. -/
lemma bal_conds (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    (l + 1) ^ 5 ≤ 2 ^ bB l h ∧ l ≤ 2 * (uB l h + bB l h) ∧ uB l h + bB l h ≤ l := by
  have hβ : (l + 1) ^ 5 ≤ 2 ^ bB l h := by
    refine (pow_five_le l).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := bexp_lt hl
    show bexp l ≤ zexp l (kk l + 1 - h)
    unfold zexp
    split_ifs with hj
    · have h2 : pre l (kk l + 1 - h) ≤ LL l := by rw [← pre_kk hl]; exact pre_mono l hj
      omega
    · exact le_rfl
  have hsum : uB l h + bB l h = zexp l (kk l - h) := by
    have e : kk l + 1 - h = kk l - h + 1 := by omega
    show uu l (kk l - h) + zexp l (kk l + 1 - h) = _
    rw [e, zexp_succ hl (show kk l - h ≤ kk l by omega)]
  refine ⟨hβ, ?_, ?_⟩
  · rw [hsum]; have := zexp_lower hl (show kk l - h ≤ kk l by omega); omega
  · rw [hsum]; exact zexp_le l _ hl

/-- **Lemma 5.2's tests transport to the node wires**: if words on the qubits pass the qubit
tests of Lemma 5.2 with probability at least `1/2` for every target, their relabellings pass
(92)–(93) on the node wires with probability at least `1/2` for every target. -/
theorem relOK_prob (hl : 4095 ≤ l) {h : ℕ} (hh : h ≤ kk l + 1) {r : ℕ}
    (V : Bits (Fin r) → Op (Fin (uB l h) ⊕ Fin (bB l h)))
    (hP : ∀ A : Op (Fin (uB l h) ⊕ Fin (bB l h)),
      (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
        {ω | ∀ i j : Bits (Fin (uB l h)),
          ‖cell (V ω.1 * A * (V ω.2)ᴴ) i j‖ ≤ 16 / Real.sqrt (2 ^ uB l h) * ‖A‖ ∧
          tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i j) ≤
            (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ uB l h) * tauNorm A})
    (A : Mat (shp l) (h + 1)) :
    (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
      {ω | RelOK hl (liftOp (eW hl hh) (V ω.1)) (liftOp (eW hl hh) (V ω.2)) A} := by
  obtain ⟨A', hA'⟩ : ∃ A' : Op (Fin (uB l h) ⊕ Fin (bB l h)),
      A' = Matrix.reindex (phiW hl hh) (phiW hl hh) A := ⟨_, rfl⟩
  refine (hP A').trans (FinLaw.P_mono _ ?_)
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hA : Matrix.reindex (phiW hl hh).symm (phiW hl hh).symm A' = A := by
    rw [hA']; ext i j; simp [Matrix.reindex_apply]
  have hprod : toIx (enc0L l) (encBL hl) (h + 1) (liftOp (eW hl hh) (V ω.1)) * A *
      (toIx (enc0L l) (encBL hl) (h + 1) (liftOp (eW hl hh) (V ω.2)))ᴴ =
      Matrix.reindex (phiW hl hh).symm (phiW hl hh).symm (V ω.1 * A' * (V ω.2)ᴴ) := by
    rw [toIx_liftOp_eW, toIx_liftOp_eW, ← hA, conjTranspose_reindex,
      ← Matrix.coe_reindexRingEquiv ℂ (phiW hl hh).symm, ← map_mul, ← map_mul]
  have hRu : ((shp l).R h : ℝ) = 2 ^ uB l h := by simp [shp]
  have hnA : ‖A'‖ = ‖A‖ := by rw [hA']; exact normB_reindex _ _
  refine ⟨fun c => ?_, fun c => ?_⟩
  · rw [hprod, blkOf_reindex_phiW, normB_reindex, hRu, ← hnA]
    exact (hω (iotaB hl h c.1) (iotaB hl h c.2)).1
  · have hdh : ((shp l).dim h : ℝ) = (Fintype.card (Bits (Fin (bB l h))) : ℝ) := by
      rw [← card_Ix_bits hl hh, card_Ix]
    have hdh1 : ((shp l).dim (h + 1) : ℝ) =
        (Fintype.card (Bits (Fin (uB l h) ⊕ Fin (bB l h))) : ℝ) := by
      rw [← card_Ix (shp l) (h + 1)]
      exact_mod_cast Fintype.card_congr (phiW hl hh)
    rw [hprod, blkOf_reindex_phiW, hRu]
    have := (hω (iotaB hl h c.1) (iotaB hl h c.2)).2
    unfold tauNorm at this
    unfold tau
    rw [fnorm_reindex, hdh, hdh1,
      show fnorm A = fnorm A' by rw [hA']; exact (fnorm_reindex _ _).symm]
    push_cast
    exact this

end Transport

/-! ### Relabelling the data wires of a circuit -/

section Circuits

variable {P P' T : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype T]
  [DecidableEq T]

omit [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] [Fintype T] [DecidableEq T] in
lemma wc_data (e : P ≃ P') : WireCompat (Sum.map e id : P ⊕ T → P' ⊕ T) Sum.inl Sum.inl e where
  inj_f := Sum.map_injective.2 ⟨e.injective, Function.injective_id⟩
  inj_i₁ := Sum.inl_injective
  inj_i₂ := Sum.inl_injective
  inj_h := e.injective
  comm := fun _ => rfl
  temp := by
    rintro (a | a) ha
    · exact absurd ⟨a, rfl⟩ ha
    · rintro ⟨q, hq⟩
      simp at hq

/-- **An implementation with its data wires relabelled** implements the relabelled operator. -/
lemma implements_mapD {c : Circ (P ⊕ T)} {V : Op P} (hc : Implements c (cleanEmb P T) V)
    (e : P ≃ P') : Implements (c.map (Sum.map e id)) (cleanEmb P' T) (liftOp e V) := by
  rw [Graded.cleanEmb_eq] at hc ⊢
  exact hc.map (wc_data e)

end Circuits

/-! ### The seed family of Lemma 5.2 -/

section Family

variable (hB : BalancingStatement)
include hB

/-- The constant `C` of Lemma 5.2. -/
noncomputable def balC : ℝ := hB.choose

/-- The exponent `K` of Lemma 5.2 (temporaries at most `(l+1)^K`). -/
noncomputable def balK : ℕ := hB.choose_spec.choose

lemma balC_pos : 0 < balC hB := hB.choose_spec.choose_spec.1

/-- Lemma 5.2 at the node of height `h + 1`: unitary seeded words on the qubits, at most
`C (l+1)^3` seed bits, a separate elementary circuit for each seed with at most `C (l+1)^4`
operations on the qubits and `(l+1)^K` temporaries, and the qubit tests passed with probability at
least `1/2` for every target. -/
lemma bal_node (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    ∃ (r : ℕ) (V : Bits (Fin r) → Op (Fin (uB l h) ⊕ Fin (bB l h))),
      (∀ ω, V ω ∈ unitaryGroup (Bits (Fin (uB l h) ⊕ Fin (bB l h))) ℂ) ∧
      ((r : ℝ) ≤ balC hB * (l + 1) ^ 3 ∧ ∃ t : ℕ, t ≤ (l + 1) ^ balK hB ∧
        ∀ ω, ∃ c : Circ ((Fin (uB l h) ⊕ Fin (bB l h)) ⊕ Fin t), c.Elem ∧
          Implements c (cleanEmb (Fin (uB l h) ⊕ Fin (bB l h)) (Fin t)) (V ω) ∧
          (c.opCount : ℝ) ≤ balC hB * (l + 1) ^ 4) ∧
      ∀ A : Op (Fin (uB l h) ⊕ Fin (bB l h)),
        (1 / 2 : ℝ) ≤ ((bitsLaw r).prod (bitsLaw r)).P
          {ω | ∀ i j : Bits (Fin (uB l h)),
            ‖cell (V ω.1 * A * (V ω.2)ᴴ) i j‖ ≤ 16 / Real.sqrt (2 ^ uB l h) * ‖A‖ ∧
            tauNorm (cell (V ω.1 * A * (V ω.2)ᴴ) i j) ≤
              (1 + 1 / ((l : ℝ) + 1)) / Real.sqrt (2 ^ uB l h) * tauNorm A} := by
  have hBal := hB.choose_spec.choose_spec.2
  obtain ⟨h5, hlo, hhi⟩ := bal_conds hl hh
  obtain ⟨r, t, V, hr, ht, hVu, hc, hP⟩ := hBal l (uB l h) (bB l h) hl h5 hlo hhi
  refine ⟨r, V, fun ω => (hVu ω).1, ⟨hr, t, ht, hc⟩, hP⟩

/-- The seeds and words of Lemma 5.2 for the node at height `h + 1`, relabelled to the node
wires (no seeds and the identity word outside the range of heights). -/
noncomputable def balPick (l h : ℕ) :
    Σ r : ℕ, (Bits (Fin r) → Op (DW (bexp l) (hcL l) (jcL l) (h + 1))) :=
  haveI := Classical.dec (4095 ≤ l ∧ h < kk l + 1)
  if hc : 4095 ≤ l ∧ h < kk l + 1 then
    ⟨(bal_node hB hc.1 hc.2).choose,
      fun ω => liftOp (eW hc.1 hc.2.le) ((bal_node hB hc.1 hc.2).choose_spec.choose ω)⟩
  else ⟨0, fun _ => 1⟩

lemma balPick_mem (l h : ℕ) :
    ∀ ω, (balPick hB l h).2 ω ∈ unitaryGroup (Bits (DW (bexp l) (hcL l) (jcL l) (h + 1))) ℂ := by
  have key : ∀ p : Σ r : ℕ, (Bits (Fin r) → Op (DW (bexp l) (hcL l) (jcL l) (h + 1))),
      p = balPick hB l h →
        ∀ ω, p.2 ω ∈ unitaryGroup (Bits (DW (bexp l) (hcL l) (jcL l) (h + 1))) ℂ := by
    intro p hp
    by_cases hc : 4095 ≤ l ∧ h < kk l + 1
    · rw [balPick, dif_pos hc] at hp
      subst hp
      exact fun ω => liftOp_mem_unitaryGroup (eW hc.1 hc.2.le).injective
        ((bal_node hB hc.1 hc.2).choose_spec.choose_spec.1 ω)
    · rw [balPick, dif_neg hc] at hp
      subst hp
      exact fun _ => one_mem _
  exact key _ rfl

/-- **The seed family of Lemma 5.2 on the node wires.** -/
noncomputable def balFamily (l : ℕ) : SeedFamily l where
  r h := (balPick hB l h).1
  V h := (balPick hB l h).2
  V_mem h := balPick_mem hB l h

/-- **Independent seed pairs of the family of Lemma 5.2 pass (92)–(93) with probability at
least `1/2`**, for `l ≥ 4095`, each `h < kk l + 1` and each target. -/
theorem seedProb_balFamily (hl : 4095 ≤ l) : SeedProb (balFamily hB l) hl := by
  intro h hh A
  show (1 / 2 : ℝ) ≤ ((bitsLaw (balPick hB l h).1).prod (bitsLaw (balPick hB l h).1)).P
    {sd | RelOK hl ((balPick hB l h).2 sd.1) ((balPick hB l h).2 sd.2) A}
  have key : ∀ p : Σ r : ℕ, (Bits (Fin r) → Op (DW (bexp l) (hcL l) (jcL l) (h + 1))),
      p = balPick hB l h → (1 / 2 : ℝ) ≤ ((bitsLaw p.1).prod (bitsLaw p.1)).P
        {sd | RelOK hl (p.2 sd.1) (p.2 sd.2) A} := by
    intro p hp
    have hc : 4095 ≤ l ∧ h < kk l + 1 := ⟨hl, hh⟩
    rw [balPick, dif_pos hc] at hp
    subst hp
    exact relOK_prob hl hh.le _ (bal_node hB hl hh).choose_spec.choose_spec.2.2 A
  exact key _ rfl

/-- For `l ≥ 4095` and `h < kk l + 1`, **each word of the family of Lemma 5.2 has its own elementary circuit on the node wires**:
at most `C (l+1)^3` seed bits, and for every seed a circuit with at most `C (l+1)^4` operations
and at most `(l+1)^K` temporaries implementing the word. (Coherent execution needs one reversible layout
for all seeds and modes; that is part of the selection.) -/
theorem balFamily_seeds (hl : 4095 ≤ l) {h : ℕ} (hh : h < kk l + 1) :
    (((balFamily hB l).r h : ℕ) : ℝ) ≤ balC hB * (l + 1) ^ 3 ∧
      ∃ t : ℕ, t ≤ (l + 1) ^ balK hB ∧
        ∀ ω, ∃ c : Circ (DW (bexp l) (hcL l) (jcL l) (h + 1) ⊕ Fin t), c.Elem ∧
          Implements c (cleanEmb (DW (bexp l) (hcL l) (jcL l) (h + 1)) (Fin t))
            ((balFamily hB l).V h ω) ∧
          (c.opCount : ℝ) ≤ balC hB * (l + 1) ^ 4 := by
  show (((balPick hB l h).1 : ℕ) : ℝ) ≤ balC hB * (l + 1) ^ 3 ∧
      ∃ t : ℕ, t ≤ (l + 1) ^ balK hB ∧
        ∀ ω : Bits (Fin (balPick hB l h).1),
          ∃ c : Circ (DW (bexp l) (hcL l) (jcL l) (h + 1) ⊕ Fin t), c.Elem ∧
          Implements c (cleanEmb (DW (bexp l) (hcL l) (jcL l) (h + 1)) (Fin t))
            ((balPick hB l h).2 ω) ∧
          (c.opCount : ℝ) ≤ balC hB * (l + 1) ^ 4
  have key : ∀ p : Σ r : ℕ, (Bits (Fin r) → Op (DW (bexp l) (hcL l) (jcL l) (h + 1))),
      p = balPick hB l h →
        ((p.1 : ℕ) : ℝ) ≤ balC hB * (l + 1) ^ 3 ∧
        ∃ t : ℕ, t ≤ (l + 1) ^ balK hB ∧
          ∀ ω : Bits (Fin p.1),
            ∃ c : Circ (DW (bexp l) (hcL l) (jcL l) (h + 1) ⊕ Fin t), c.Elem ∧
            Implements c (cleanEmb (DW (bexp l) (hcL l) (jcL l) (h + 1)) (Fin t)) (p.2 ω) ∧
            (c.opCount : ℝ) ≤ balC hB * (l + 1) ^ 4 := by
    intro p hp
    have hc : 4095 ≤ l ∧ h < kk l + 1 := ⟨hl, hh⟩
    rw [balPick, dif_pos hc] at hp
    subst hp
    obtain ⟨hr, t, ht, hcirc⟩ := (bal_node hB hl hh).choose_spec.choose_spec.2.1
    refine ⟨hr, t, ht, fun ω => ?_⟩
    obtain ⟨c, hcE, hcI, hcO⟩ := hcirc ω
    refine ⟨c.map (Sum.map (eW hl hh.le) id),
      hcE.map (Sum.map_injective.2 ⟨(eW hl hh.le).injective, Function.injective_id⟩),
      implements_mapD hcI _, ?_⟩
    rw [Circ.opCount_map]
    exact hcO
  exact key _ rfl

/-- **The family of Lemma 5.2 supplies seed pairs passing the compiler's tests**, at every
layout. -/
theorem absSupply_balFamily (l : ℕ) (hl : 4095 ≤ l) : AbsSupply (balFamily hB l) hl :=
  absSupply_of_rel _ hl (relSupply_of_prob _ hl (seedProb_balFamily hB hl))

/-- **`FixedAccuracyStatement` (approximation and global modes) from Lemma 5.2 and the selection for the finite core**: the finite core of
the family of Lemma 5.2 needs only its selection, with its own constant `C_sel`. -/
theorem fixedAccuracy_of_balancing_finite (Csel : ℝ)
    (hsel : SelectWith (finCore (balFamily hB) (absSupply_balFamily hB)) Csel) :
    FixedAccuracyStatement :=
  fixedAccuracy_of_finite (balFamily hB) (absSupply_balFamily hB) Csel hsel

end Family

end Round

end Graded
