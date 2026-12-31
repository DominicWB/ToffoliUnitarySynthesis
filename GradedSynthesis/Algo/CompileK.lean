import GradedSynthesis.Algo.SoundX
import GradedSynthesis.Algo.Bounds

/-!
# The compiler with given charges and the explicit interface (Theorem 2.2)

The compiler `Algo.compile` charges its arithmetic by formulas and relabels its input through the
numbering `eBits` of the interface, which is only required to exist. The executed compiler of
Theorem 2.2 relabels through the explicit numbering (`Algo.trIS` with `Round.eDataX`) and is
charged the cost of the computations it actually performs. This file states the compiler for
**arbitrary charges** and an arbitrary initial target, and proves its properties from bounds on
the charges:

* `compileG pc tc ac rc A₀ m`: the public charge `pc`, then the `P = 2^{k+1}` stages from `A₀`
  with the charges `tc` (a draw at a node), `ac` (an attempt) and `rc` (a residual update);
* `outs_compileG`: every returned family is a list of `P` descriptions passing the root tests
  along the residual chain from `A₀`;
* `compileG_fail`: it returns nothing with probability at most `P (nodes + 1) 2^{−m}`;
* `stage_ecostG`, `compileG_ecost`: its expected cost is at most `pc + P (Bst + B_rc)` when the
  charges are at most those of `compile` (`Tn`, `Bac`) and the residual charge at most `B_rc`;
* `trX N p M`, `inv_initX`: the initial target relabelled through the explicit interface, and
  its invariant;
* **`compileG_sound`**: every family returned from `trX N p M` is sound at the explicit
  selection circuit `selX` (`SoundAt` for the core `Level.KX`).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Round Sec5 Depth Prog Precision Upper

section Gen

variable {l : ℕ} (hl : 4095 ≤ l)

/-- **One stage with charges at most those of `compile` costs at most `Bst`** in expectation. -/
lemma stage_ecostG {E : ℕ}
    (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair (walshFam l) h → ℕ)
    (ac : STree (walshFam l) (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ)
    (htc : ∀ h A sd, Adm E (h + 1) A → tc h A sd ≤ Tn l E h)
    (hac : ∀ (A : Mat (shp l) (kk l + 1)), Inv E A → ∀ S, Fixed (alS l) (aS l) (kk l + 1)
      (basesT hl _ S) A → ∀ ω, ac S A ω ≤ Bac l E)
    (m : ℕ) {A : Mat (shp l) (kk l + 1)} (hA : Inv E A) :
    Rnd.ecost (stage hl (walshFam l) tc ac m A) ≤ Bst l E := by
  have hP : SeedProb (walshFam l) hl := walshFam_eq hl ▸ seedProb_walsh hl
  exact stage_ecost hl _ tc ac m hP (Adm E)
    (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child hl E) (fun h => (Tn l E h : ℝ))
    (fun h => Nat.cast_nonneg _) (fun h A sd hA => by exact_mod_cast htc h A sd hA)
    (tauL l E) (Bac l E) A (adm_root hA) (fun S _ => dyl_root hl hA S) (Nat.cast_nonneg _)
    (fun S hF ω => by exact_mod_cast hac A hA S hF ω)

end Gen

/-- **The compiler with charges `pc`, `tc`, `ac`, `rc` from the initial target `A₀`.** -/
noncomputable def compileG {N : ℕ} (pc : ℕ)
    (tc : ∀ h, Mat (shp (Fintype.card (Fin (qOf N)))) (h + 1) →
      SeedPair (walshFam (Fintype.card (Fin (qOf N)))) h → ℕ)
    (ac : STree (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Om (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (rc : Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      FDesc (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (p : ℕ) (A₀ : Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1))
    (m : ℕ) : Rnd (Option (Out N)) :=
  Rnd.tick pc (Rnd.bind (stages (hlN N) (walshFam _) tc ac rc m (2 ^ (kOf p + 1)) A₀)
    fun o => Rnd.ret (o.map fun xs => fun j => xs.getD j (dfltD (walshFam _) _)))

section Props

variable {N : ℕ} (pc : ℕ)
    (tc : ∀ h, Mat (shp (Fintype.card (Fin (qOf N)))) (h + 1) →
      SeedPair (walshFam (Fintype.card (Fin (qOf N)))) h → ℕ)
    (ac : STree (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Om (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (rc : Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      FDesc (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (p : ℕ) (A₀ : Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1))

/-- **Every returned family** is a list of `2^{k+1}` descriptions passing the root tests along
the residual chain from `A₀`, extended by the default description. -/
lemma outs_compileG {m : ℕ} {o : Out N} (h : Rnd.Outs (compileG pc tc ac rc p A₀ m) (some o)) :
    ∃ xs, xs.length = 2 ^ (kOf p + 1) ∧ ChainOK (hlN N) (walshFam _) A₀ xs ∧
      o = fun j => xs.getD j (dfltD (walshFam _) _) := by
  simp only [compileG, Rnd.outs_tick] at h
  rw [Rnd.outs_bind] at h
  obtain ⟨r, hr, h2⟩ := h
  rw [Rnd.outs_ret] at h2
  cases r with
  | none => simp at h2
  | some xs =>
    simp only [Option.map_some, Option.some.injEq] at h2
    obtain ⟨hlen, hch⟩ := outs_stages _ _ _ _ _ _ _ _ _ hr
    exact ⟨xs, hlen, hch, h2⟩

/-- **The compiler returns nothing with probability at most `P (nodes + 1) 2^{−m}`** from an
initial target of the invariant. -/
theorem compileG_fail {E : ℕ} (hE : eB (Fintype.card (Fin (qOf N)))
      (kk (Fintype.card (Fin (qOf N))) + 1) ≤ E) (hA₀ : Inv E A₀) (m : ℕ) :
    Rnd.prob (compileG pc tc ac rc p A₀ m) (fun o => o = none) ≤
      ((2 ^ (kOf p + 1) : ℕ) : ℝ) * ((nodes (Fintype.card (Fin (qOf N)))
        (kk (Fintype.card (Fin (qOf N))) + 1) + 1 : ℕ) * (1 / 2) ^ m) := by
  unfold compileG
  rw [prob_map_none]
  exact stages_fail (hlN N) (walshFam _) _ _ _ m (Inv E)
    (by positivity) (fun A hA => stage_fail' (hlN N) _ _ m hA)
    (fun A x hA hx => inv_next (hlN N) hE _ _ m hA hx) _ _ hA₀

/-- **The expected cost of the compiler** with charges at most those of `compile`: the public
charge plus `P (Bst + B_rc)`. -/
theorem compileG_ecost {E : ℕ} (hE : eB (Fintype.card (Fin (qOf N)))
      (kk (Fintype.card (Fin (qOf N))) + 1) ≤ E) (hA₀ : Inv E A₀)
    (htc : ∀ h A sd, Adm E (h + 1) A → tc h A sd ≤ Tn (Fintype.card (Fin (qOf N))) E h)
    (hac : ∀ A, Inv E A → ∀ S, Fixed (alS (Fintype.card (Fin (qOf N))))
      (aS (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1)
      (basesT (hlN N) _ S) A → ∀ ω, ac S A ω ≤ Bac (Fintype.card (Fin (qOf N))) E)
    {Brc : ℝ} (hBrc : 0 ≤ Brc) (hrc : ∀ A x, Inv E A → (rc A x : ℝ) ≤ Brc) (m : ℕ) :
    Rnd.ecost (compileG pc tc ac rc p A₀ m) ≤
      (pc : ℝ) + ((2 ^ (kOf p + 1) : ℕ) : ℝ) * (Bst (Fintype.card (Fin (qOf N))) E + Brc) := by
  unfold compileG
  rw [ecost_map]
  refine (add_le_add_iff_left (_ : ℝ)).2 ?_
  exact stages_ecost (hlN N) (walshFam _) _ _ rc m (Inv E) hBrc
    (fun A hA => stage_ecostG (hlN N) tc ac htc hac m hA)
    (fun A x hA _ => hrc A x hA) (fun A x hA hx => inv_next (hlN N) hE _ _ m hA hx) _ _ hA₀

/-- **The expected cost of the compiler for arbitrary charge bounds**: draws at height `h + 1`
charged at most `Tb h` below admissible targets, attempts at most `Bb` for trees passing the
envelopes, residual updates at most `Brc`: the public charge plus
`P (searchB + 2 (leaves · |LQ| · τ + Bb) + Brc)`. -/
theorem compileG_ecostG {E : ℕ} (hE : eB (Fintype.card (Fin (qOf N)))
      (kk (Fintype.card (Fin (qOf N))) + 1) ≤ E) (hA₀ : Inv E A₀)
    (Tb : ℕ → ℝ) (hTb0 : ∀ h, 0 ≤ Tb h)
    (htc : ∀ h A sd, Adm E (h + 1) A → (tc h A sd : ℝ) ≤ Tb h)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hac : ∀ A, Inv E A → ∀ S, Fixed (alS (Fintype.card (Fin (qOf N))))
      (aS (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1)
      (basesT (hlN N) _ S) A → ∀ ω, (ac S A ω : ℝ) ≤ Bb)
    {Brc : ℝ} (hBrc : 0 ≤ Brc) (hrc : ∀ A x, Inv E A → (rc A x : ℝ) ≤ Brc) (m : ℕ) :
    Rnd.ecost (compileG pc tc ac rc p A₀ m) ≤
      (pc : ℝ) + ((2 ^ (kOf p + 1) : ℕ) : ℝ) *
        ((searchB (Fintype.card (Fin (qOf N))) (walshFam (Fintype.card (Fin (qOf N)))).r Tb
            (kk (Fintype.card (Fin (qOf N))) + 1) +
          2 * ((leaves (Fintype.card (Fin (qOf N))) (kk (Fintype.card (Fin (qOf N))) + 1) *
            Fintype.card (LQ (shp (Fintype.card (Fin (qOf N))))) : ℕ) *
              (tauL (Fintype.card (Fin (qOf N))) E : ℝ) + Bb)) + Brc) := by
  unfold compileG
  rw [ecost_map]
  refine (add_le_add_iff_left (_ : ℝ)).2 ?_
  have hP : SeedProb (walshFam (Fintype.card (Fin (qOf N)))) (hlN N) :=
    walshFam_eq (hlN N) ▸ seedProb_walsh (hlN N)
  exact stages_ecost (hlN N) (walshFam _) _ _ rc m (Inv E) hBrc
    (fun A hA => stage_ecost (hlN N) _ tc ac m hP (Adm E)
      (fun h A hA => ⟨hA.2.1, hA.2.2.1⟩) (adm_child (hlN N) E) Tb hTb0
      (fun h A sd hA => htc h A sd hA) (tauL _ E) Bb A (adm_root hA)
      (fun S _ => dyl_root (hlN N) hA S) hBb0 (fun S hF ω => hac A hA S hF ω))
    (fun A x hA _ => hrc A x hA) (fun A x hA hx => inv_next (hlN N) hE _ _ m hA hx) _ _ hA₀

end Props

/-! ### The initial target with the explicit interface -/

/-- **The initial target** `A₀ = c̃ (1 − ρ) M̄` relabelled to the data index through the explicit
interface. -/
noncomputable def trX (N p : ℕ) (M : InMat N) :
    Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) :=
  trIS (Fin (qOf N)) (hlN N) (eDataX _ (hlN N)) (initT p (ctil p) M.val)

/-- The initial target satisfies the invariant of the root targets at every exponent
`E ≥ E₀`. -/
lemma inv_initX {N p : ℕ} (M : InMat N) {E : ℕ} (hE : E0 p M.size ≤ E)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) : Inv E (trX N p M) := by
  obtain ⟨h1, h2⟩ := ctil_spec p
  have hn : ‖trX N p M‖ ≤ 2⁻¹ ^ 10 := by
    unfold trX
    rw [norm_trIS]
    have := (initT_spec p h1 h2 hU₀ hM).1
    have hs := amp_choice.2
    unfold cRad at hs
    linarith
  refine ⟨hn, ?_⟩
  obtain ⟨a, ha, ha'⟩ := ctil_num p
  have hsc : GD (2 * p + 23) (2 * p + 14) ((ctil p * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) := by
    rw [ha]; exact GD.ofInt_div a ha'
  have hP := padUnit_gd (k := qOf N) (inMat_gd M)
  have h3 := MGD.smul hsc hP
  have h4 : MGD (2 * p + 23 + M.size) _ (trX N p M) := fun i j => h3 _ _
  have h5 := (h4.of_norm (hn.trans (by norm_num))).lift_le hE
  refine MGD.cast rfl ?_ h5
  unfold E0 at hE ⊢
  omega

/-- **Soundness of every returned family**: a family returned by the compiler from the
initial target with the explicit interface is sound at the explicit selection circuit `selX`
(`SoundAt` for `Level.KX`), whatever the charges. -/
theorem compileG_sound {N p : ℕ} (M : InMat N) (hN : 2 ≤ N) (hp : 1 ≤ p)
    {U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM : ‖M.val - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (pc : ℕ)
    (tc : ∀ h, Mat (shp (Fintype.card (Fin (qOf N)))) (h + 1) →
      SeedPair (walshFam (Fintype.card (Fin (qOf N)))) h → ℕ)
    (ac : STree (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      Om (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (rc : Mat (shp (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) →
      FDesc (walshFam (Fintype.card (Fin (qOf N)))) (kk (Fintype.card (Fin (qOf N))) + 1) → ℕ)
    (m : ℕ) (o : Out N) (ho : Rnd.Outs (compileG pc tc ac rc p (trX N p M) m) (some o)) :
    SoundAt Level.KX (Kup (Level.KX.toScheme Level.selectFor_KX)) p M.val U₀ o
      (Fintype.card (Level.RtSel.TWRt (Fintype.card (Fin (qOf N))) (kOf p + 1))) (selX N p o) := by
  obtain ⟨xs, hlen, hch, rfl⟩ := outs_compileG pc tc ac rc p _ ho
  have hacc := accepted_of_chainOK_KX (N := N) (p := p) _ (hlN N) (dfltD (walshFam _) _) xs hlen hch
  obtain ⟨h1, h2⟩ := ctil_spec p
  exact soundAt_selX hN hp h1 h2 hU₀ hM _ hacc

end Algo

end Graded
