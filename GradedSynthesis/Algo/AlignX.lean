import GradedSynthesis.Algo.ListX
import GradedSynthesis.Algo.CostXSetup

/-!
# Successive corrections from a complex dyadic input (Proposition 8.2(i))

Proposition 8.2(i) starts from a complex dyadic `d × d` matrix `R₀` with `‖R₀‖ ≤ c = 2^{−10}`,
`d = 2^l` the root dimension of the layout (`dim_root`). The input is given entrywise, as for
the compiler of Theorem 2.2 (`InMat`, `DyC`): every entry has dyadic real and imaginary parts
`a/2^e`, and `|M|` is the maximum bit length of the numerators and denominators; as in the setup
`setupXC` of the compiler, `|M|` enters the counted computation of the common exponent.

* `tgtIn M`: the input relabelled to the data index of the root layout by the ranks (`rkIx`),
  an isometry (`norm_tgtIn`).
* `dyNumC E z`: the counted numerators of a complex dyadic `z` at the exponent `E`
  (`gdv_dyNumC`: they represent `z` when its exponents are at most `E`).
* **`alignXC l M`**: the counted alignment of the input at the common exponent
  `E = Er l 0 |M| = max(|M| + 23, eB (k + 1))`, computed by `ErC`; `toC_alignXC`: its value is
  the matrix of numerators of `M` at `E`; `alignXC_rep`: it represents the input target in the
  representation of the executed compiler (`rep_root_iff`: the numerators of a root target are
  those of the target relabelled to `d × d`); `inv_tgtIn`: for `‖M‖ ≤ c` the input target
  satisfies the invariant `Inv E`; `alignXC_cost_le_Z`: its cost is at most `Z^{32}`,
  `Z = (2^l)^5 (|M| + 2)`.
* `capLC l P`: the counted cap `⌈log₂ P⌉ + 3 l + 2` (`capLC_cost_le_Z`).
* `corrIn hl P M r`: the alignment and the cap, then the successive corrections `corrX`
  (`Algo/ListX.lean`) with at most `r` trials.
* **`prop72X`** (Proposition 8.2(i)). Assume `l ≥ 4095`, `P ≥ 1` and a raw complex dyadic
  matrix `M` with `‖M.val‖ ≤ 2⁻¹⁰`. Every returned list consists of `P` programs with the
  exact numerators of their clean blocks and of the targets `R_1, …, R_P` satisfying Eq. (249)
  along the residual chain from the input target (`CorrW`); the procedure fails within `r`
  trials with probability at most `2^{−r}`; its expected bit cost, the alignment and the cap
  included, is at most `1204 ((2^l)^5 (P + |M| + 2))^{190} ≤ 1204 (2^l + P + |M| + 2)^{1140}`,
  for every `r`: polynomial in `d = 2^l`, the number `P` of programs and the input bit length.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace X

open Exec Round Sec5 Depth

variable {l : ℕ}

/-! ### The input in the root layout -/

/-- **The target of a `d × d` input in the root layout**, `d = dim (k + 1) = 2^l`: the input
relabelled to the data index by its ranks (`rkIx`). -/
noncomputable def tgtIn (M : InMat ((shp l).dim (kk l + 1))) : Mat (shp l) (kk l + 1) :=
  M.val.submatrix (rkIx (shp l) (kk l + 1)) (rkIx (shp l) (kk l + 1))

/-- The relabelling is an isometry. -/
lemma norm_tgtIn (M : InMat ((shp l).dim (kk l + 1))) : ‖tgtIn M‖ = ‖M.val‖ := by
  have h := normB_reindex (rkIx (shp l) (kk l + 1)).symm M.val
  rw [Matrix.reindex_apply, Equiv.symm_symm] at h
  exact h

/-- **The counted numerators of a complex dyadic at the exponent `E`**: a difference of exponents
and a shift per part. -/
def dyNumC (E : ℕ) (z : DyC) : Cnt (ℤ × ℤ) := do
  let kr ← Gen.subC E z.re.exp
  let x ← shlZ z.re.num kr
  let ki ← Gen.subC E z.im.exp
  let y ← shlZ z.im.num ki
  pure (x, y)

/-- The value of the counted numerators. -/
lemma dyNumC_val (E : ℕ) (z : DyC) : (dyNumC E z).val =
    (z.re.num * 2 ^ (E - z.re.exp), z.im.num * 2 ^ (E - z.im.exp)) := by
  simp [dyNumC]

/-- **The numerators at `E` represent the complex dyadic** when its exponents are at most `E`. -/
lemma gdv_dyNumC {E : ℕ} {z : DyC} (hre : z.re.exp ≤ E) (him : z.im.exp ≤ E) :
    gdv E (dyNumC E z).val = z.val := by
  rw [dyNumC_val, gdv, DyC.val, Complex.mk_eq_add_mul_I, Dy.val, Dy.val]
  push_cast
  rw [pow_sub_eq hre, pow_sub_eq him]
  field_simp

/-- **The cost of the numerators**: four operations on numbers below `2^{E + 1}`, for a complex
dyadic with numerators below `2^E` and exponents at most `E`. -/
lemma dyNumC_cost_le {E : ℕ} {z : DyC} (hre : z.re.exp ≤ E) (him : z.im.exp ≤ E)
    (hnr : z.re.num.natAbs < 2 ^ E) (hni : z.im.num.natAbs < 2 ^ E) :
    (dyNumC E z).cost ≤ 4 * cB (E + 1) := by
  have hE : E < 2 ^ (E + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  have h2 : 2 ^ E < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c1 : Exec.cN E z.re.exp ≤ cB (E + 1) := cN_le_cB hE (by omega)
  have c2 : Exec.cN E z.im.exp ≤ cB (E + 1) := cN_le_cB hE (by omega)
  have p1 : 2 ^ (E - z.re.exp) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ (E - z.im.exp) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c3 : Exec.cN z.re.num.natAbs (2 ^ (E - z.re.exp)) ≤ cB (E + 1) :=
    cN_le_cB (by omega) (by omega)
  have c4 : Exec.cN z.im.num.natAbs (2 ^ (E - z.im.exp)) ≤ cB (E + 1) :=
    cN_le_cB (by omega) (by omega)
  simp only [dyNumC, cost_bind, Gen.subC_cost, Gen.subC_val, shlZ_cost, cost_pure, add_zero]
  omega

/-- **The counted alignment of the input** at the common exponent
`E = Er l 0 |M| = max(|M| + 23, eB (k + 1))`: the exponent (`ErC`), then the numerators of all
entries at `E`, in the order of the ranks of the data index. -/
def alignXC (l : ℕ) (M : InMat ((shp l).dim (kk l + 1))) : Cnt (TX l (kk l + 1)) := do
  let E ← ErC l 0 M.size
  tab2C _ _ fun a b => dyNumC E (M a b)

/-- The value of the counted alignment. -/
lemma alignXC_val (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXC l M).val = fun a b => (dyNumC (Er l 0 M.size) (M a b)).val := by
  simp [alignXC]

/-- The exponents of the entries and the input size are at most the common exponent. -/
lemma exp_le_Er {N : ℕ} (M : InMat N) (u v : Fin N) :
    (M u v).re.exp ≤ Er l 0 M.size ∧ (M u v).im.exp ≤ Er l 0 M.size ∧
      M.size ≤ Er l 0 M.size := by
  have h := M.size_le u v
  have h1 : (M u v).re.exp + 1 ≤ (M u v).size :=
    (le_max_right _ _).trans (le_max_left (M u v).re.size (M u v).im.size)
  have h2 : (M u v).im.exp + 1 ≤ (M u v).size :=
    (le_max_right _ _).trans (le_max_right (M u v).re.size (M u v).im.size)
  have h3 : E0 0 M.size ≤ Er l 0 M.size := le_max_left _ _
  unfold E0 at h3
  exact ⟨by omega, by omega, by omega⟩

/-- **The counted alignment computes the numerators of the input** at the common exponent. -/
lemma toC_alignXC (M : InMat ((shp l).dim (kk l + 1))) :
    toC (Er l 0 M.size) (alignXC l M).val = M.val := by
  ext a b
  rw [alignXC_val, toC_apply]
  obtain ⟨h1, h2, -⟩ := exp_le_Er (l := l) M a b
  exact gdv_dyNumC h1 h2

/-- **The numerators of a root target are the numerators of a `d × d` matrix**: `Y` represents
the target `R` at `E` iff `toC E Y` is `R` relabelled to `d × d` by the ranks of the data
index. In particular the numerators of the targets returned by `prop72X` are the numerators of
complex dyadic `d × d` matrices. -/
lemma rep_root_iff {hl : 4095 ≤ l} {E : ℕ} {Y : TX l (kk l + 1)} {R : Mat (shp l) (kk l + 1)} :
    (searchOps hl E).rep (kk l + 1) Y R ↔
      toC E Y = R.submatrix (rkIx (shp l) (kk l + 1)).symm (rkIx (shp l) (kk l + 1)).symm := by
  show RepI (Et l E (kk l + 1)) (kk l + 1) Y R ↔ _
  rw [Et_root]
  unfold RepI
  constructor
  · intro h
    rw [← h, Matrix.submatrix_submatrix]
    simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  · intro h
    rw [h, Matrix.submatrix_submatrix]
    simp only [Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- **The counted alignment represents the input target** at the common exponent, in the
representation of the executed compiler. -/
theorem alignXC_rep (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1))) :
    (searchOps hl (Er l 0 M.size)).rep (kk l + 1) (alignXC l M).val (tgtIn M) := by
  show RepI (Et l (Er l 0 M.size) (kk l + 1)) (kk l + 1) _ (tgtIn M)
  rw [Et_root]
  unfold RepI tgtIn
  rw [toC_alignXC]

/-- **The input target satisfies the invariant at the common exponent** when `‖M‖ ≤ c`: its
entries lie in `2^{−E} ℤ[i]` with numerators below `2^{E + 1}`. -/
theorem inv_tgtIn (M : InMat ((shp l).dim (kk l + 1))) (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) :
    Inv (Er l 0 M.size) (tgtIn M) := by
  have hn : ‖tgtIn M‖ ≤ 2⁻¹ ^ 10 := by rw [norm_tgtIn]; exact hM
  refine ⟨hn, ?_⟩
  have hS : M.size ≤ Er l 0 M.size := by
    have h3 : E0 0 M.size ≤ Er l 0 M.size := le_max_left _ _
    unfold E0 at h3
    omega
  have h1 := (inMat_gd M).lift_le hS
  have h2 : MGD (Er l 0 M.size) (2 * M.size + (Er l 0 M.size - M.size)) (tgtIn M) :=
    fun i j => h1 _ _
  exact h2.of_norm (hn.trans (by norm_num))

/-! ### Costs -/

/-- **The cost of the alignment**: the common exponent and `d² = 4^l` entries, each four
operations on numbers below `2^{E + 1}`. -/
theorem alignXC_cost_le (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXC l M).cost ≤ (ErC l 0 M.size).cost +
      2 ^ l * (2 ^ l * (4 * cB (Er l 0 M.size + 1) + 1) + 1) := by
  have hd := dim_root hl
  have h := tab2C_cost_le (m := (shp l).dim (kk l + 1)) (n := (shp l).dim (kk l + 1))
    (B := 4 * cB (Er l 0 M.size + 1)) (fun a b => dyNumC (Er l 0 M.size) (M a b)) (fun a b => by
      obtain ⟨h1, h2, hS⟩ := exp_le_Er (l := l) M a b
      obtain ⟨n1, n2⟩ := natAbs_num_lt M a b
      have : 2 ^ M.size ≤ 2 ^ Er l 0 M.size := Nat.pow_le_pow_right (by norm_num) hS
      exact dyNumC_cost_le h1 h2 (by omega) (by omega))
  have e : (shp l).dim (kk l + 1) * ((shp l).dim (kk l + 1) * (4 * cB (Er l 0 M.size + 1) + 1) +
      1) = 2 ^ l * (2 ^ l * (4 * cB (Er l 0 M.size + 1) + 1) + 1) := by
    generalize 4 * cB (Er l 0 M.size + 1) = B
    rw [hd]
  rw [e] at h
  simp only [alignXC, cost_bind, ErC_val]
  omega

/-- **The cost of the alignment is polynomial**: at most `Z^{32}`, `Z = (2^l)^5 (|M| + 2)`. -/
theorem alignXC_cost_le_Z (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1))) :
    (alignXC l M).cost ≤ Zb l 0 M.size ^ 32 := by
  have hZ := hZ2 hl 0 M.size
  have hZ1' := hZ1 hl 0 M.size
  have h1 := alignXC_cost_le hl M
  have h2 := ErC_cost_le l 0 M.size
  have pS' := pS (l := l) 0 M.size
  have pc' : ∀ c, c ≤ 4096 → Pb (Zb l 0 M.size) c 1 := fun c hc => pc hl 0 M.size hc
  have hS6 : Pb (Zb l 0 M.size) (0 + M.size + 6) 3 :=
    Pb.mono hZ1' (((pc' 0 (by norm_num)).add hZ pS').add hZ (pc' 6 (by norm_num))) le_rfl
  have t2 : Pb (Zb l 0 M.size) (3 * cB (0 + M.size + 6)) 31 :=
    Pb.mono hZ1' ((pc' 3 (by norm_num)).mul (pB hl 0 M.size hS6)) (by norm_num)
  have t3 : Pb (Zb l 0 M.size) (90 * vS l) 31 :=
    Pb.mono hZ1' ((pc' 90 (by norm_num)).mul (pvS hl 0 M.size)) (by norm_num)
  have t4 : Pb (Zb l 0 M.size) ((l + 1) * (120 * wS l + 8 * cB (zE l (l + 1)))) 31 :=
    Pb.mono hZ1' (((pl hl 0 M.size).add hZ (pc' 1 (by norm_num))).mul
      (((pc' 120 (by norm_num)).mul (pwS hl 0 M.size)).add hZ
        ((pc' 8 (by norm_num)).mul (pB hl 0 M.size (pzE hl 0 M.size))))) (by norm_num)
  have t5 : Pb (Zb l 0 M.size) (cB (0 + M.size + 6 + zE l (l + 1))) 31 :=
    Pb.mono hZ1' (pB hl 0 M.size (hS6.add hZ (pzE hl 0 M.size))) (by norm_num)
  have hE1 : Pb (Zb l 0 M.size) (Er l 0 M.size + 1) 2 :=
    Pb.mono hZ1' ((pE hl 0 M.size).add hZ (pc' 1 (by norm_num))) le_rfl
  have t6 : Pb (Zb l 0 M.size) (2 ^ l * (2 ^ l * (4 * cB (Er l 0 M.size + 1) + 1) + 1)) 31 :=
    Pb.mono hZ1' ((p2l hl 0 M.size).mul (((p2l hl 0 M.size).mul
      (((pc' 4 (by norm_num)).mul (pB hl 0 M.size hE1)).add hZ (pc' 1 (by norm_num)))).add hZ
        (pc' 1 (by norm_num)))) (by norm_num)
  unfold Pb at t2 t3 t4 t5 t6
  have h16 : 16 ≤ Zb l 0 M.size := (small_le hl (by norm_num)).trans (D_le_Z hl 0 M.size)
  have hpow : 16 * Zb l 0 M.size ^ 31 ≤ Zb l 0 M.size ^ 32 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ h16 |>.trans (le_of_eq (by ring))
  omega

/-- **The counted cap** `⌈log₂ P⌉ + 3 l + 2` of the successive corrections. -/
def capLC (l P : ℕ) : Cnt ℕ := do
  let c ← clogC P
  let t ← Gen.mulC 3 l
  let s ← addN c t
  addN s 2

/-- The counted cap is `capL l P`. -/
@[simp] lemma capLC_val (l P : ℕ) : (capLC l P).val = capL l P := by
  simp [capLC, capL, Gen.mulC_val, addN_val]

/-- **The cost of the counted cap** is at most `Z^{32}`, `Z = (2^l)^5 (P + S + 2)`, for every
`S`. -/
theorem capLC_cost_le_Z (hl : 4095 ≤ l) (P S : ℕ) : (capLC l P).cost ≤ Zb l P S ^ 32 := by
  have hZ := hZ2 hl P S
  have hZ1' := hZ1 hl P S
  have pc' : ∀ c, c ≤ 4096 → Pb (Zb l P S) c 1 := fun c hc => pc hl P S hc
  have hc := clogC_cost_le (n := P) (Z := P) Nat.lt_two_pow_self
  have hcl : Nat.clog 2 P ≤ P := clog_le_self P
  have hW : ∀ a, a ≤ P + 3 * l + 1 → a < 2 ^ (P + 3 * l + 2) := fun a ha =>
    lt_of_le_of_lt ha (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have c1 : Exec.cN 3 l ≤ cB (P + 3 * l + 2) := cN_le_cB (hW 3 (by omega)) (hW l (by omega))
  have c2 : Exec.cN (Nat.clog 2 P) (3 * l) ≤ cB (P + 3 * l + 2) :=
    cN_le_cB (hW _ (by omega)) (hW _ (by omega))
  have c3 : Exec.cN (Nat.clog 2 P + 3 * l) 2 ≤ cB (P + 3 * l + 2) :=
    cN_le_cB (hW _ (by omega)) (hW 2 (by omega))
  have hP1 : Pb (Zb l P S) (P + 1) 2 :=
    Pb.mono hZ1' ((pp hl P S).add hZ (pc' 1 (by norm_num))) le_rfl
  have t1 : Pb (Zb l P S) ((P + 1) * (3 * cB (P + 1))) 31 :=
    Pb.mono hZ1' (hP1.mul ((pc' 3 (by norm_num)).mul (pB hl P S hP1))) (by norm_num)
  have hPl : Pb (Zb l P S) (P + 3 * l + 2) 4 :=
    Pb.mono hZ1' (((pp hl P S).add hZ ((pc' 3 (by norm_num)).mul (pl hl P S))).add hZ
      (pc' 2 (by norm_num))) (by norm_num)
  have t2 : Pb (Zb l P S) (3 * cB (P + 3 * l + 2)) 31 :=
    Pb.mono hZ1' ((pc' 3 (by norm_num)).mul (pB hl P S hPl)) (by norm_num)
  unfold Pb at t1 t2
  have h16 : 16 ≤ Zb l P S := (small_le hl (by norm_num)).trans (D_le_Z hl P S)
  have hpow : 16 * Zb l P S ^ 31 ≤ Zb l P S ^ 32 := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ h16 |>.trans (le_of_eq (by ring))
  simp only [capLC, cost_bind, clogC_val, Gen.mulC_cost, Gen.mulC_val, addN_cost, addN_val]
  omega

/-- `Z = (2^l)^5 (P + S + 2) ≤ (2^l + P + S + 2)^6`. -/
lemma Zb_le_pow (l P S : ℕ) : Zb l P S ≤ (2 ^ l + P + S + 2) ^ 6 := by
  unfold Zb
  generalize 2 ^ l = D
  have h1 : D ≤ D + P + S + 2 := by omega
  have h2 : P + S + 2 ≤ D + P + S + 2 := by omega
  generalize D + P + S + 2 = T at h1 h2 ⊢
  calc D ^ 5 * (P + S + 2) ≤ T ^ 5 * T := Nat.mul_le_mul (Nat.pow_le_pow_left h1 5) h2
    _ = T ^ 6 := by ring

/-! ### Proposition 8.2(i) -/

/-- **The successive corrections from a complex dyadic input** (Proposition 8.2(i)): charge the
counted alignment of the input `M` at the common exponent `E = Er l 0 |M|` and the counted cap,
then run the successive corrections `corrX` from the numerators of the input target at `E`, with
at most `r` trials. -/
noncomputable def corrIn (hl : 4095 ≤ l) (P : ℕ) (M : InMat ((shp l).dim (kk l + 1))) (r : ℕ) :
    Rnd (Option (List (FDesc (walshFam l) (kk l + 1) × BXX l × TX l (kk l + 1)))) :=
  Rnd.tick ((alignXC l M).cost + (capLC l P).cost)
    (corrX hl (E := Er l 0 M.size) (le_max_right _ _) P (alignXC l M).val r)

/-- **Proposition 8.2(i): successive corrections from a complex dyadic input in expected
polynomial time.** Let `l ≥ 4095`, `d = 2^l` the root dimension, and `M` a complex dyadic
`d × d` matrix with `‖M‖ ≤ c = 2^{−10}`, given entrywise with input size `|M|`. For every number
`P ≥ 1` of programs, the procedure `corrIn` (alignment at `E = Er l 0 |M|`, then the
successive corrections with at most `r` trials):
* returns only lists of `P` entries `(x_j, B_j, Y_j)` satisfying Eq. (249) along the residual
  chain from the input target `R_0 = tgtIn M` (`CorrW`): `‖decBlock x_j − R_j‖ ≤ c/4`,
  `R_{j+1} = 2 (R_j − decBlock x_j)`, with the exact numerators `B_j` of the clean blocks at
  `E + 1` and `Y_j` of the targets `R_{j+1}` at `E`;
* returns nothing with probability at most `2^{−r}`;
* has expected bit cost, the alignment and the cap included, at most
  `1204 ((2^l)^5 (P + |M| + 2))^{190}`, hence at most `1204 (2^l + P + |M| + 2)^{1140}`, for
  every `r`. -/
theorem prop72X (hl : 4095 ≤ l) (M : InMat ((shp l).dim (kk l + 1)))
    (hM : ‖M.val‖ ≤ 2⁻¹ ^ 10) {P : ℕ} (hP : 1 ≤ P) (r : ℕ) :
    (∀ zs, Rnd.Outs (corrIn hl P M r) (some zs) →
      zs.length = P ∧ CorrW hl (Er l 0 M.size) (tgtIn M) zs) ∧
    Rnd.prob (corrIn hl P M r) (fun o => o = none) ≤ (1 / 2) ^ r ∧
    Rnd.ecost (corrIn hl P M r) ≤ 1204 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) ∧
    Rnd.ecost (corrIn hl P M r) ≤ 1204 * ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
  have hE : eB l (kk l + 1) ≤ Er l 0 M.size := le_max_right _ _
  obtain ⟨hout, hfail, hcost, -⟩ := prop72X_list hl hE (inv_tgtIn M hM) (alignXC_rep hl M) hP r
  -- the cost in powers of `Z = (2^l)^5 (P + |M| + 2)`
  have hZ := hZ2 hl P M.size
  have hZ1' := hZ1 hl P M.size
  have hZZ : Zb l 0 M.size ≤ Zb l P M.size := by
    unfold Zb; exact Nat.mul_le_mul_left _ (by omega)
  have a1 : (alignXC l M).cost ≤ Zb l P M.size ^ 32 :=
    (alignXC_cost_le_Z hl M).trans (Nat.pow_le_pow_left hZZ 32)
  have a2 := capLC_cost_le_Z hl P M.size
  have hEP : Er l 0 M.size ≤ Er l P M.size := max_le_max (by unfold E0; omega) le_rfl
  have pE' : Pb (Zb l P M.size) (Er l 0 M.size) 1 := Pb.le hEP (pE hl P M.size)
  have hW : Pb (Zb l P M.size) (P * ((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63) 190 :=
    (pp hl P M.size).mul (((pD hl P M.size 5 le_rfl).mul
      (pE'.add hZ (pc hl P M.size (c := 2) (by norm_num)))).pow 63)
  unfold Pb at hW
  have h32 : Zb l P M.size ^ 32 ≤ Zb l P M.size ^ 190 := Nat.pow_le_pow_right hZ1' (by norm_num)
  have hcost' : Rnd.ecost (corrIn hl P M r) ≤ 1204 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
    have e1 : (((alignXC l M).cost + (capLC l P).cost : ℕ) : ℝ) ≤
        2 * ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
      have : (alignXC l M).cost + (capLC l P).cost ≤ 2 * Zb l P M.size ^ 190 := by omega
      exact_mod_cast this
    have e2 : (P : ℝ) * ((((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63 : ℕ) : ℝ) ≤
        ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by
      have : ((P * ((2 ^ l) ^ 5 * (Er l 0 M.size + 2)) ^ 63 : ℕ) : ℝ) ≤
          ((Zb l P M.size ^ 190 : ℕ) : ℝ) := by exact_mod_cast hW
      rwa [Nat.cast_mul] at this
    show Rnd.ecost (Rnd.tick _ (corrX hl hE P (alignXC l M).val r)) ≤ _
    rw [Rnd.ecost_tick]
    linarith
  refine ⟨fun zs h => hout zs h, hfail, hcost', hcost'.trans ?_⟩
  have hT : Zb l P M.size ^ 190 ≤ (2 ^ l + P + M.size + 2) ^ 1140 := by
    calc Zb l P M.size ^ 190 ≤ ((2 ^ l + P + M.size + 2) ^ 6) ^ 190 :=
          Nat.pow_le_pow_left (Zb_le_pow l P M.size) 190
      _ = (2 ^ l + P + M.size + 2) ^ 1140 := by rw [← pow_mul]
  have hT' : ((Zb l P M.size ^ 190 : ℕ) : ℝ) ≤ ((2 ^ l + P + M.size + 2 : ℕ) : ℝ) ^ 1140 := by
    exact_mod_cast hT
  linarith

end X

end Algo

end Graded
