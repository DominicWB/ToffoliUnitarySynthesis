import GradedSynthesis.Algo.CostXFinal

/-!
# Successive corrections (Proposition 8.2(i))

Proposition 8.2(i): *for `l ≥ 4095` and `m ≥ 1`, given a complex dyadic target `R₀` with `‖R₀‖ ≤ c = 2^{−10}`, the classical
algorithm returns `m` programs `ω_j`, their exact clean blocks `B_j` and the targets
`R_1, …, R_m` with `‖R_j − B_j‖ ≤ c/4` and `R_{j+1} = 2 (R_j − B_j)` for `0 ≤ j < m`
(Eq. (250)); all `B_j` and `R_j` are complex dyadic, and the expected number of bit operations is
polynomial in `d`, `m` and the bit length of the input.* The procedure is the executed stages of
`Algo/SimX.lean`, each followed by the executed residual update, returning besides the
programs their explicit blocks and the explicit residual targets, and restarted with fresh
coins until it returns (`Rnd.lvTrunc`, `Algo/Restart.lean`). The alignment of a complex dyadic
input at the common exponent is in `Algo/AlignX.lean`.

**For explicit operations `O`, `G`** (`XSearch`, `XStage`) and a target `A` of the invariant of
`G` represented by `X`:

* `stagesXL G m P X`: the `P` executed stages returning, for every stage, the description `x_j`,
  its explicit block and the explicit next target (the value of the executed residual update);
  `map_stagesXL`: forgetting the blocks and the targets gives the executed stages `stagesX`, so
  that its failure probability and expected cost are those of `stagesX` (`prob_stagesXL_none`,
  `ecost_stagesXL`);
* `ChainX G A zs`: **the successive corrections along the residual chain** `A_0 = A`,
  `A_{j+1} = 2 (A_j − B_j)` for the decoded blocks `B_j = decBlock x_j`: `‖B_j − A_j‖ ≤ c/4`, the
  explicit block is the canonical block of `x_j`, the explicit next target represents `A_{j+1}`
  and `A_{j+1}` satisfies the invariant; `outs_stagesXL`: every returned list has `P` entries and
  satisfies `ChainX`;
* `listX G m P X r`: the procedure truncated after `r` trials; `listX_fail_of`,
  `listX_ecost_of`: it fails with probability at most `2^{−r}` and has expected cost at most
  `2 (E[cost of one trial] + 1)`, for every `r`, when one trial fails with probability at most
  `1/2`; `listX_fail`, `listX_ecost`: the same from bounds on one stage (`stages_fail`,
  `stages_ecost`).

**At the root layout** of the compiler (`stageOps`, `Algo/StageX.lean`), for `l ≥ 4095`, `P ≥ 1`, a common
exponent `E ≥ eB (k + 1)` and a target `A` with `Inv E A` given by its numerators `X` at `E`:

* `capL l P = ⌈log₂ P⌉ + 3 l + 2`: the cap of every loop; `capL_spec`: with it the `P` stages fail
  with probability at most `1/2` (`nodes ≤ (2^l)³`);
* `corrX hl hE P X r`: the successive corrections; `CorrW hl E A zs`: Eq. (250) with the exact
  numerators of the clean blocks at `E + 1` and of the targets at `E`; `corrW_resid`: the same in
  indexed form, with the targets `R_j = Precision.resid A B j`;
* **`prop72X_list`** (Proposition 8.2(i)): every returned list has `P` entries and satisfies
  `CorrW`, the procedure fails within `r` trials with probability at most `2^{−r}`, and its
  expected bit cost is at most `1202 P ((2^l)^5 (E + 2))^{63} ≤ 1202 (2^l + P + E + 2)^{379}`, for
  every `r`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Rnd Round Sec5 Depth

/-! ### The executed stages with their explicit outputs -/

section Gen

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l} {O : XSearch hl F} (G : XStage O)

/-- **The executed stages with their explicit outputs**: `P` executed stages, each target being
the executed residual of the previous one (as in `stagesX`); every entry of the returned list is
the description of the stage, its explicit block and the explicit next target. -/
def stagesXL (m : ℕ) : (P : ℕ) → O.T (kk l + 1) →
    Rnd (Option (List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))))
  | 0, _ => ret (some [])
  | P + 1, X => Rnd.bind (stageX G m X) fun o => match o with
    | none => ret none
    | some p =>
      let Y := G.resid X p.2
      tick Y.cost (Rnd.bind (stagesXL m P Y.val) fun r => ret (r.map ((p.1, p.2, Y.val) :: ·)))

/-- **Forgetting the blocks and the targets gives the executed stages.** -/
theorem map_stagesXL (m : ℕ) : ∀ (P : ℕ) (X : O.T (kk l + 1)),
    map (Option.map (List.map Prod.fst)) (stagesXL G m P X) = stagesX G m P X
  | 0, _ => rfl
  | P + 1, X => by
    show map _ (Rnd.bind (stageX G m X) _) = Rnd.bind (stageX G m X) _
    refine bind_sim' (f := fun a => a) (map_id' _) fun o _ => ?_
    cases o with
    | none => rfl
    | some p =>
      show tick _ (map _ (Rnd.bind (stagesXL G m P (G.resid X p.2).val) _)) =
        tick _ (Rnd.bind (stagesX G m P (G.resid X p.2).val) _)
      congr 1
      refine bind_sim' (map_stagesXL m P _) fun r _ => ?_
      cases r <;> rfl

/-- The executed stages with their explicit outputs fail exactly as the executed stages. -/
lemma prob_stagesXL_none (m P : ℕ) (X : O.T (kk l + 1)) :
    prob (stagesXL G m P X) (fun o => o = none) = prob (stagesX G m P X) (fun o => o = none) := by
  rw [← map_stagesXL G m P X, prob_map]
  congr 1
  funext o
  cases o <;> simp

/-- The executed stages with their explicit outputs cost exactly as the executed stages. -/
lemma ecost_stagesXL (m P : ℕ) (X : O.T (kk l + 1)) :
    ecost (stagesXL G m P X) = ecost (stagesX G m P X) := by
  rw [← map_stagesXL G m P X, ecost_map']

/-- **The successive corrections along the residual chain** started at `A`: for every entry
`(x, B, Y)` at the target `A_j`, the decoded block of `x` is within `c/4` of `A_j`, `B` is the
canonical explicit block of `x`, `Y` represents the next target `A_{j+1} = 2 (A_j − decBlock x)`
(`nextT`, Eq. (250)) and `A_{j+1}` satisfies the invariant of `G`. -/
def ChainX : Mat (shp l) (kk l + 1) → List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1)) → Prop
  | _, [] => True
  | A, z :: zs => ‖decBlock hl z.1 - A‖ ≤ 2⁻¹ ^ 10 / 4 ∧ z.2.1 = G.canonB z.1 ∧
      O.rep (kk l + 1) z.2.2 (nextT hl F A z.1) ∧ G.Q (nextT hl F A z.1) ∧
      ChainX (nextT hl F A z.1) zs

/-- **Every returned list has `P` entries and gives the successive corrections** along the
residual chain started at the target `A` represented by `X`. -/
theorem outs_stagesXL (m : ℕ) : ∀ (P : ℕ) (X : O.T (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (zs : List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))),
    O.rep _ X A → G.Q A → Outs (stagesXL G m P X) (some zs) → zs.length = P ∧ ChainX G A zs
  | 0, X, A, zs, _, _, h => by
    simp only [stagesXL, outs_ret, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial⟩
  | P + 1, X, A, zs, hX, hQ, h => by
    simp only [stagesXL] at h
    rw [outs_bind] at h
    obtain ⟨o, ho, h2⟩ := h
    cases o with
    | none => simp at h2
    | some p =>
      have hA := G.Q_env A hQ
      have hb := outs_stageX G m hX hA ho
      have hx : Outs (stage hl F (tcO O) (acO G) m A) (some p.1) := by
        rw [← sim_stage G m hX hA]; exact outs_map_of ho
      have hQ' := G.Q_next _ _ m A p.1 hQ hx
      have hY : O.rep _ (G.resid X p.2).val (nextT hl F A p.1) := by
        rw [hb]; exact G.resid_rep X A p.1 hX hQ'
      simp only [outs_tick] at h2
      rw [outs_bind] at h2
      obtain ⟨r, hr, h3⟩ := h2
      rw [outs_ret] at h3
      cases r with
      | none => simp at h3
      | some ys =>
        simp only [Option.map_some, Option.some.injEq] at h3
        subst h3
        obtain ⟨hlen, hch⟩ := outs_stagesXL m P _ _ ys hY hQ' hr
        exact ⟨by simp [hlen], outs_stage hl F _ _ m hx, hb, hY, hQ', hch⟩

/-! ### Restarts -/

/-- **The successive corrections, restarted**: the executed stages with their explicit outputs,
restarted with fresh coins until they return, truncated after `r` trials. -/
def listX (m P : ℕ) (X : O.T (kk l + 1)) (r : ℕ) :
    Rnd (Option (List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1)))) :=
  Rnd.lvTrunc 0 (stagesXL G m P X) (fun _ => 0) r

/-- **Every returned list has `P` entries and gives the successive corrections.** -/
theorem listX_outs (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {r : ℕ}
    {zs : List (FDesc F (kk l + 1) × G.BX × O.T (kk l + 1))}
    (h : Outs (listX G m P X r) (some zs)) : zs.length = P ∧ ChainX G A zs :=
  outs_stagesXL G m P X A zs hX hQ (outs_lvTrunc _ _ _ _ h)

/-- **The restarted procedure fails within `r` trials with probability at most `2^{−r}`** when
one trial fails with probability at most `1/2`. -/
theorem listX_fail_of (m P : ℕ) (X : O.T (kk l + 1))
    (h1 : prob (stagesX G m P X) (fun o => o = none) ≤ 1 / 2) (r : ℕ) :
    prob (listX G m P X r) (fun o => o = none) ≤ (1 / 2) ^ r := by
  refine prob_lvTrunc_none _ _ _ ?_ r
  rw [prob_stagesXL_none]
  exact h1

/-- **The expected cost of the restarted procedure** is at most twice the expected cost of one
trial plus two, for every number of trials, when one trial fails with probability at most
`1/2`. -/
theorem listX_ecost_of (m P : ℕ) (X : O.T (kk l + 1))
    (h1 : prob (stagesX G m P X) (fun o => o = none) ≤ 1 / 2) (r : ℕ) :
    ecost (listX G m P X r) ≤ 2 * (ecost (stagesX G m P X) + 1) := by
  have h := ecost_lvTrunc_le 0 (stagesXL G m P X) (fun _ => 0)
    (by rw [prob_stagesXL_none]; exact h1) (E := 0) (fun _ _ => le_rfl) r
  rw [ecost_stagesXL] at h
  unfold listX
  push_cast at h
  linarith

/-- **The `P` executed stages fail with probability at most `P δ`** when every stage at a target
of the invariant fails with probability at most `δ` (`stages_fail`). -/
theorem stagesX_fail (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ A, G.Q A → prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) ≤ δ) :
    prob (stagesX G m P X) (fun o => o = none) ≤ P * δ := by
  rw [sim_stages G m P X A hX hQ]
  exact stages_fail hl F _ _ _ m G.Q hδ0 hδ (fun A x hA hx => G.Q_next _ _ m A x hA hx) P A hQ

/-- **The expected cost of the `P` executed stages** is at most `P (B_stage + B_res)`
(`stages_ecost`). -/
theorem stagesX_ecost (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {Bst Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hst : ∀ A, G.Q A → ecost (stage hl F (tcO O) (acO G) m A) ≤ Bst)
    (hrc : ∀ A x, G.Q A → Outs (stage hl F (tcO O) (acO G) m A) (some x) →
      (rcO G A x : ℝ) ≤ Brc) :
    ecost (stagesX G m P X) ≤ P * (Bst + Brc) := by
  rw [sim_stages G m P X A hX hQ]
  exact stages_ecost hl F _ _ _ m G.Q hBrc hst hrc (fun A x hA hx => G.Q_next _ _ m A x hA hx)
    P A hQ

/-- **The restarted procedure fails within `r` trials with probability at most `2^{−r}`** when
every stage fails with probability at most `δ` and `P δ ≤ 1/2`. -/
theorem listX_fail (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ A, G.Q A → prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) ≤ δ)
    (hP : P * δ ≤ 1 / 2) (r : ℕ) :
    prob (listX G m P X r) (fun o => o = none) ≤ (1 / 2) ^ r :=
  listX_fail_of G m P X ((stagesX_fail G m P hX hQ hδ0 hδ).trans hP) r

/-- **The expected cost of the restarted procedure** is at most `2 (P (B_stage + B_res) + 1)`,
for every number of trials, when every stage fails with probability at most `δ`, `P δ ≤ 1/2`,
every stage costs at most `B_stage` in expectation and every residual update at most `B_res`. -/
theorem listX_ecost (m P : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hQ : G.Q A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ A, G.Q A → prob (stage hl F (tcO O) (acO G) m A) (fun o => o = none) ≤ δ)
    (hP : P * δ ≤ 1 / 2) {Bst Brc : ℝ} (hBrc : 0 ≤ Brc)
    (hst : ∀ A, G.Q A → ecost (stage hl F (tcO O) (acO G) m A) ≤ Bst)
    (hrc : ∀ A x, G.Q A → Outs (stage hl F (tcO O) (acO G) m A) (some x) →
      (rcO G A x : ℝ) ≤ Brc) (r : ℕ) :
    ecost (listX G m P X r) ≤ 2 * (P * (Bst + Brc) + 1) := by
  have h1 := listX_ecost_of G m P X ((stagesX_fail G m P hX hQ hδ0 hδ).trans hP) r
  have h2 := stagesX_ecost G m P hX hQ hBrc hst hrc
  linarith

end Gen

/-! ### The successive corrections at the root layout -/

namespace X

section Walsh

variable {l : ℕ}

/-- **The cap of the successive corrections**: `m = ⌈log₂ P⌉ + 3 l + 2` rounds on every loop. -/
def capL (l P : ℕ) : ℕ := Nat.clog 2 P + 3 * l + 2

/-- **With the cap `capL` the failure bound of the `P` stages is at most `1/2`**:
`P (nodes + 1) 2^{−m} ≤ 1/2`, since `nodes ≤ (2^l)³`; by `stage_fail'` and `stages_fail`, one
trial of the successive corrections then fails with probability at most `1/2`. -/
lemma capL_spec (hl : 4095 ≤ l) (P : ℕ) :
    (P : ℝ) * (((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ capL l P) ≤ 1 / 2 := by
  have hn : nodes l (kk l + 1) ≤ (2 ^ l) ^ 3 := nodes_le3 hl
  have hP : P ≤ 2 ^ Nat.clog 2 P := Nat.le_pow_clog (by norm_num) P
  have hn1 : ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ l) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ l) ^ 3 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h2 : (nodes l (kk l + 1) : ℝ) ≤ ((2 : ℝ) ^ l) ^ 3 := by exact_mod_cast hn
    push_cast
    linarith
  have hP' : (P : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 P := by exact_mod_cast hP
  have e : (2 : ℝ) ^ Nat.clog 2 P * (2 * ((2 : ℝ) ^ l) ^ 3 * (1 / 2) ^ capL l P) = 1 / 2 := by
    have e1 : (1 / 2 : ℝ) ^ capL l P =
        (1 / 2) ^ Nat.clog 2 P * ((1 / 2) ^ l) ^ 3 * (1 / 2) ^ 2 := by
      unfold capL
      rw [pow_add, pow_add, ← pow_mul, mul_comm l 3]
    have e2 : (2 : ℝ) ^ Nat.clog 2 P * (1 / 2) ^ Nat.clog 2 P = 1 := by
      rw [← mul_pow]; norm_num
    have e3 : ((2 : ℝ) ^ l) ^ 3 * ((1 / 2) ^ l) ^ 3 = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [e1]
    calc (2 : ℝ) ^ Nat.clog 2 P * (2 * ((2 : ℝ) ^ l) ^ 3 *
          ((1 / 2) ^ Nat.clog 2 P * ((1 / 2) ^ l) ^ 3 * (1 / 2) ^ 2))
        = 2 * ((2 : ℝ) ^ Nat.clog 2 P * (1 / 2) ^ Nat.clog 2 P) *
            (((2 : ℝ) ^ l) ^ 3 * ((1 / 2) ^ l) ^ 3) * (1 / 2) ^ 2 := by ring
      _ = 1 / 2 := by rw [e2, e3]; norm_num
  calc (P : ℝ) * (((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ capL l P)
      ≤ (2 : ℝ) ^ Nat.clog 2 P * (2 * ((2 : ℝ) ^ l) ^ 3 * (1 / 2) ^ capL l P) := by
        gcongr
    _ = 1 / 2 := e

/-- **The successive corrections of Proposition 8.2(i)** at the root layout `l` and the common
exponent `E ≥ eB (k + 1)`, from the numerators `X` of the target at `E`: the `P` executed stages
of the compiler (`stageOps`) with the cap `capL l P` on every loop, each followed by the executed
residual `2 (A − B)` at `E`, restarted with fresh coins until they return, truncated after `r`
trials. Every entry of a returned list is a program, the numerators of its clean block at
`E + 1` and the numerators of the next target at `E`. -/
noncomputable def corrX (hl : 4095 ≤ l) {E : ℕ} (hE : eB l (kk l + 1) ≤ E) (P : ℕ)
    (X : TX l (kk l + 1)) (r : ℕ) :
    Rnd (Option (List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))) :=
  listX (stageOps (hl := hl) hE) (capL l P) P X r

/-- **The successive corrections along the residual chain (Eq. (250))** started at the target
`R`: for every entry `(x, B, Y)` at the target `R_j`, the clean block `decBlock x` of the
program `x` is within `c/4` of `R_j`, `B` are the numerators `canonBE x` of the clean block at
the exponent `E + 1`, which represent it exactly, `Y` are the numerators at `E` of the next target
`R_{j+1} = 2 (R_j − decBlock x)`, and `R_{j+1}` satisfies the invariant `Inv E` (norm at most `c`,
entries in `2^{−E} ℤ[i]` with numerators below `2^{E + 1}`). -/
def CorrW (hl : 4095 ≤ l) (E : ℕ) : Mat (shp l) (kk l + 1) →
    List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)) → Prop
  | _, [] => True
  | R, z :: zs => ‖decBlock hl z.1 - R‖ ≤ 2⁻¹ ^ 10 / 4 ∧
      z.2.1 = canonBE (hl := hl) (E := E) z.1 ∧ RepX (E + 1) z.2.1 (decBlock hl z.1) ∧
      (searchOps hl E).rep (kk l + 1) z.2.2 ((2 : ℂ) • (R - decBlock hl z.1)) ∧
      Inv E ((2 : ℂ) • (R - decBlock hl z.1)) ∧ CorrW hl E ((2 : ℂ) • (R - decBlock hl z.1)) zs

/-- The successive corrections of the executed stages of the compiler give Eq. (250) with the
exact numerators of the clean blocks. -/
lemma corrW_of_chainX {hl : 4095 ≤ l} {E : ℕ} (hE : eB l (kk l + 1) ≤ E) :
    ∀ (zs : List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))
      (R : Mat (shp l) (kk l + 1)) (Y : TX l (kk l + 1)),
      (searchOps hl E).rep (kk l + 1) Y R → ChainX (stageOps (hl := hl) hE) R zs →
        CorrW hl E R zs
  | [], _, _, _, _ => trivial
  | z :: zs, R, Y, hY, ⟨h1, h2, h3, h4, h5⟩ => by
    have hB : RepX (E + 1) z.2.1 (decBlock hl z.1) := by
      rw [show z.2.1 = canonBE (hl := hl) (E := E) z.1 from h2]
      exact repX_canonBE hY h4
    exact ⟨h1, h2, hB, h3, h4, corrW_of_chainX hE zs _ z.2.2 h3 h5⟩

/-- **Eq. (250) in indexed form**: for the targets `R_0 = A`, `R_{j+1} = 2 (R_j − B_j)` of the
clean blocks `B_j = decBlock x_j` of the listed programs (`Precision.resid`), every entry `j`
of a list satisfying `CorrW` has `‖B_j − R_j‖ ≤ c/4`, the exact numerators of `B_j` at `E + 1`,
the numerators of `R_{j+1}` at `E`, and `Inv E R_{j+1}`. -/
theorem corrW_resid {hl : 4095 ≤ l} {E : ℕ}
    (d : FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)) :
    ∀ (zs : List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))
      (A : Mat (shp l) (kk l + 1)), CorrW hl E A zs → ∀ j < zs.length,
      ‖decBlock hl (zs.getD j d).1 -
          Precision.resid A (fun i => decBlock hl (zs.getD i d).1) j‖ ≤ 2⁻¹ ^ 10 / 4 ∧
        (zs.getD j d).2.1 = canonBE (hl := hl) (E := E) (zs.getD j d).1 ∧
        RepX (E + 1) (zs.getD j d).2.1 (decBlock hl (zs.getD j d).1) ∧
        (searchOps hl E).rep (kk l + 1) (zs.getD j d).2.2
          (Precision.resid A (fun i => decBlock hl (zs.getD i d).1) (j + 1)) ∧
        Inv E (Precision.resid A (fun i => decBlock hl (zs.getD i d).1) (j + 1))
  | [], _, _, j, hj => absurd hj (by simp)
  | z :: zs, A, ⟨h1, h2, h3, h4, h5, h6⟩, j, hj => by
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Precision.resid]
      exact ⟨h1, h2, h3, h4, h5⟩
    | succ j =>
      have ih := corrW_resid d zs _ h6 j (by simpa using hj)
      have e1 := resid_succ_shift A (fun i => decBlock hl ((z :: zs).getD i d).1) j
      have e2 := resid_succ_shift A (fun i => decBlock hl ((z :: zs).getD i d).1) (j + 1)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e1 e2
      rw [e1, e2, List.getD_cons_succ]
      exact ih

/-- `P ((2^l)^5 (E + 2))^{63} ≤ (2^l + P + E + 2)^{379}`. -/
lemma pow_le_379 (l P E : ℕ) :
    P * ((2 ^ l) ^ 5 * (E + 2)) ^ 63 ≤ (2 ^ l + P + E + 2) ^ 379 := by
  generalize 2 ^ l = D
  have h1 : D ≤ D + P + E + 2 := by omega
  have h2 : E + 2 ≤ D + P + E + 2 := by omega
  have h3 : P ≤ D + P + E + 2 := by omega
  generalize D + P + E + 2 = T at h1 h2 h3 ⊢
  calc P * (D ^ 5 * (E + 2)) ^ 63 ≤ T * (T ^ 5 * T) ^ 63 := by gcongr
    _ = T ^ 379 := by ring

/-- **Proposition 8.2(i): the successive corrections in expected polynomial time.** Let
`l ≥ 4095`, `E ≥ eB (k + 1)` a common exponent and `A` a target with `‖A‖ ≤ c = 2^{−10}` whose
entries lie in `2^{−E} ℤ[i]` with numerators below `2^{E + 1}` (`Inv E A`), given by its
numerators `X` at `E`. For every number `P ≥ 1` of programs, the successive corrections
`corrX` (at most `r` trials):
* return only lists of `P` entries `(x_j, B_j, Y_j)` satisfying Eq. (250) along the residual
  chain from `R_0 = A` (`CorrW`): `‖decBlock x_j − R_j‖ ≤ c/4`, `R_{j+1} = 2 (R_j − decBlock x_j)`,
  with the exact numerators `B_j` of the clean blocks at `E + 1` and `Y_j` of the targets
  `R_{j+1}` at `E` (`corrW_resid`: indexed form);
* return nothing with probability at most `2^{−r}`;
* have expected bit cost at most `1202 P ((2^l)^5 (E + 2))^{63}`, hence at most
  `1202 (2^l + P + E + 2)^{379}`, for every `r`. -/
theorem prop72X_list (hl : 4095 ≤ l) {E : ℕ} (hE : eB l (kk l + 1) ≤ E)
    {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) {X : TX l (kk l + 1)}
    (hX : (searchOps hl E).rep (kk l + 1) X A) {P : ℕ} (hP : 1 ≤ P) (r : ℕ) :
    (∀ zs, Rnd.Outs (corrX hl hE P X r) (some zs) → zs.length = P ∧ CorrW hl E A zs) ∧
    Rnd.prob (corrX hl hE P X r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (corrX hl hE P X r) ≤
      1202 * (P : ℝ) * ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) ∧
    Rnd.ecost (corrX hl hE P X r) ≤ 1202 * ((2 ^ l + P + E + 2 : ℕ) : ℝ) ^ 379 := by
  have hδ0 : (0 : ℝ) ≤ ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ capL l P := by positivity
  have hδ : ∀ A', Inv E A' → Rnd.prob (stage hl (walshFam l) (tcO (searchOps hl E))
      (acO (stageOps (hl := hl) hE)) (capL l P) A') (fun o => o = none) ≤
        ((nodes l (kk l + 1) + 1 : ℕ) : ℝ) * (1 / 2) ^ capL l P :=
    fun A' hA' => stage_fail' hl _ _ _ hA'
  -- the expected cost
  have hcost : Rnd.ecost (corrX hl hE P X r) ≤
      1202 * (P : ℝ) * ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by
    have hSP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
    have hst : ∀ A', Inv E A' → Rnd.ecost (stage hl (walshFam l) (tcO (searchOps hl E))
        (acO (stageOps (hl := hl) hE)) (capL l P) A') ≤
        searchB l (walshFam l).r (fun h => 7 * (Tn l E h : ℝ)) (kk l + 1) +
          2 * ((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) * (tauL l E : ℝ) +
            ((300 * Bac l E : ℕ) : ℝ)) :=
      fun A' hA' => stage_ecostL hl _ _ _ (capL l P) hSP (Adm E)
        (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) (fun h => 7 * (Tn l E h : ℝ))
        (fun h => mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (fun h A sd hA => by exact_mod_cast tcO_le hl E h A sd hA) (tauL l E)
        ((300 * Bac l E : ℕ) : ℝ) A' (adm_root hA') (fun S _ => dyl_root hl hA' S)
        (Nat.cast_nonneg _) (fun S hF hL ω => by exact_mod_cast acO_le hl hE A' hA' S hF hL ω)
    have h := listX_ecost (stageOps (hl := hl) hE) (capL l P) P hX hA hδ0 hδ (capL_spec hl P)
      (Brc := ((4 * resArith l E : ℕ) : ℝ)) (Nat.cast_nonneg _) hst
      (fun A' x hA' _ => by exact_mod_cast rcO_le hl hE A' x hA') r
    -- the bounds of one stage and one residual update at the exponent `E`
    have hEW := two_EW_le_eB (l := l)
    have h23 : 23 ≤ E := by
      have : EW l = 8 * (l + 1) ^ 2 := rfl
      nlinarith
    have hEr : Er l 0 (E - 23) = E := by
      unfold Er E0
      omega
    have h3 := Bst_le hl 0 (E - 23)
    rw [hEr] at h3
    have h4 : resArith l E ≤ Zb l 0 (E - 23) ^ 63 := by
      have := Pb.mono (hZ1 hl 0 (E - 23)) (pRes hl 0 (E - 23)) (by norm_num : 26 ≤ 63)
      rw [hEr] at this
      exact this
    have hZ : Zb l 0 (E - 23) ≤ (2 ^ l) ^ 5 * (E + 2) := by
      unfold Zb
      exact Nat.mul_le_mul_left _ (by omega)
    have hZ' : Zb l 0 (E - 23) ^ 63 ≤ ((2 ^ l) ^ 5 * (E + 2)) ^ 63 := Nat.pow_le_pow_left hZ 63
    have hc := charges_le (l := l) E (walshFam l).r
    have h1 : 1 ≤ ((2 ^ l) ^ 5 * (E + 2)) ^ 63 :=
      Nat.one_le_pow _ _ (Nat.mul_pos (by positivity) (by omega))
    unfold Bst at h3
    generalize searchB l (walshFam l).r (fun h => 7 * (Tn l E h : ℝ)) (kk l + 1) +
      2 * (((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) * (tauL l E : ℝ) +
        ((300 * Bac l E : ℕ) : ℝ)) = Y at h hc
    generalize searchB l (walshFam l).r (fun h => (Tn l E h : ℝ)) (kk l + 1) +
      2 * (((leaves l (kk l + 1) * Fintype.card (Sec5.LQ (shp l)) : ℕ) : ℝ) * (tauL l E : ℝ) +
        (Bac l E : ℝ)) = B at h3 hc
    have hZr : ((Zb l 0 (E - 23) ^ 63 : ℕ) : ℝ) ≤ ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by
      exact_mod_cast hZ'
    have h4r : (resArith l E : ℝ) ≤ ((Zb l 0 (E - 23) ^ 63 : ℕ) : ℝ) := by exact_mod_cast h4
    have h1r : (1 : ℝ) ≤ ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) := by exact_mod_cast h1
    have hPr : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    generalize ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) = W at hZr h1r ⊢
    have hR4 : (((4 * resArith l E : ℕ) : ℝ)) = 4 * (resArith l E : ℝ) := by push_cast; ring
    have hY : Y + ((4 * resArith l E : ℕ) : ℝ) ≤ 600 * W := by linarith
    have hPY : (P : ℝ) * (Y + ((4 * resArith l E : ℕ) : ℝ)) ≤ (P : ℝ) * (600 * W) :=
      mul_le_mul_of_nonneg_left hY (by linarith)
    have hPW : (1 : ℝ) ≤ (P : ℝ) * W := by nlinarith
    calc Rnd.ecost (corrX hl hE P X r)
        ≤ 2 * ((P : ℝ) * (Y + ((4 * resArith l E : ℕ) : ℝ)) + 1) := h
      _ ≤ 2 * ((P : ℝ) * (600 * W) + 1) := by linarith
      _ ≤ 1202 * (P : ℝ) * W := by nlinarith
  refine ⟨fun zs h => ?_, listX_fail (stageOps (hl := hl) hE) (capL l P) P hX hA hδ0 hδ
    (capL_spec hl P) r, hcost, hcost.trans ?_⟩
  · obtain ⟨hlen, hch⟩ := listX_outs (stageOps (hl := hl) hE) (capL l P) P hX hA h
    exact ⟨hlen, corrW_of_chainX hE zs A X hX hch⟩
  · have h' : (P : ℝ) * ((((2 ^ l) ^ 5 * (E + 2)) ^ 63 : ℕ) : ℝ) ≤
        ((2 ^ l + P + E + 2 : ℕ) : ℝ) ^ 379 := by exact_mod_cast pow_le_379 l P E
    linarith

end Walsh

end X

end Algo

end Graded
