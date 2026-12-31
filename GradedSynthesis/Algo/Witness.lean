import GradedSynthesis.Precision.Upper
import GradedSynthesis.Round.FinCore

/-!
# The returned circuit of Theorem 2.2 from explicit accepted programs

For a core `K` of the fixed-accuracy interface (descriptions, their unitaries and the work
register), the circuit of Section 9 is determined by the `P = 2^{k+1}` program descriptions
`xs j` (`P` the least power of two at least `p + 3`):

* `ampOf K N p xs`: its logical unitary, the amplified word of Lemma 9.2 (`r = 3217`) around the
  two-coin selection of the programs `xs j`, on the data `Fin (qOf N)` and the persistent work
  `AncW K N p` (program work, index and coins, mode bits, failure flag);
* `initT p c̃ M`: the initial target `A₀ = c̃ (1 − ρ) M̄` of Eq. (261), `ρ = 2^{−p−6}`, with `M̄`
  the identity padding of `M`;
* `Accepted K N p A₀ xs`: program `j` has its actual block within `c/4` of the residual target
  `A_j` of Eq. (30), the targets being computed from the **actual** blocks of the earlier
  programs;
* `Sound K C p M U₀ xs`: some selection circuit `cs` gives, through the amplified word `cAmp cs`,
  a circuit witness (`witOf`) whose logical unitary **is** `ampOf K N p xs`, which satisfies the
  three bounds of Eqs. (5)–(7) at `ℓ = p` with constant `C`, and whose full-output channel is
  within `2^{−p}` of every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`;
* **`sound_of_accepted`**: for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary and a dyadic or real scale `c̃ ∈ [(1 − ρ) 2s, 2s]` and accepted
  programs, the selection of `K` gives `Sound` with the constant `Upper.Kup`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

open Upper Coins Block Amp Precision

variable (K : Round.SchemeCore)

/-- The program work register of the returned circuit. -/
abbrev wN (N : ℕ) : ℕ := K.work (Fintype.card (Fin (qOf N)))

/-- The persistent work wires of the returned circuit: program work, index and coins, two mode
bits and the failure flag. -/
abbrev AncW (N p : ℕ) : Type := Fin (wN K N) ⊕ (Pers (kOf p) ⊕ (Fin 2 ⊕ Fin 1))

/-- The wires of the coherent selection of Proposition 3.1(ii) for the label width `k + 1`. -/
abbrev SelW (N p : ℕ) : Type := Fin 2 ⊕ (Fin (kOf p + 1) ⊕ (Fin (qOf N) ⊕ Fin (wN K N)))

/-- **The logical unitary of the circuit for the program descriptions `xs`**: the amplified word
of Lemma 9.2 with `r = 3217` around the two-coin selection of program `j` with weight
`2^{−j−1}`, `j < 2^{k+1}`. -/
noncomputable def ampOf (N p : ℕ) (xs : ℕ → K.Desc (Fin (qOf N))) :
    Op (Fin (qOf N) ⊕ AncW K N p) :=
  OddAmp.oddAmp 1608
    (Vop (D := Fin (qOf N)) (w := wN K N) (k := kOf p) fun y => K.unit (xs (progIdx y)))
    (Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)))

/-- **The initial target** `A₀ = c̃ (1 − ρ) M̄` of Eq. (261), `ρ = 2^{−p−6}`. -/
noncomputable def initT {N : ℕ} (p : ℕ) (ct : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Op (Fin (qOf N)) :=
  ((ct * (1 - (2⁻¹ : ℝ) ^ (p + 6)) : ℝ) : ℂ) • padUnit (qOf N) M

/-- **Accepted programs**: program `j < 2^{k+1}` has its actual block within `c/4` of the
residual target `A_j` (Eq. (30)) computed from the actual blocks of the earlier programs. -/
def Accepted (N p : ℕ) (A₀ : Op (Fin (qOf N))) (xs : ℕ → K.Desc (Fin (qOf N))) : Prop :=
  ∀ j < 2 ^ (kOf p + 1), ‖progBlock (K.unit (xs j)) -
    resid A₀ (fun i => progBlock (K.unit (xs i))) j‖ ≤ cRad / 4

/-- The circuit witness of the amplified word of a selection circuit `cs`, with logical unitary
`ampOf K N p xs`. -/
noncomputable def witOf {N p : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (xs : ℕ → K.Desc (Fin (qOf N)))
    (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t))
    (hU : Implements (cAmp cs) (EG (Fin (qOf N)) (wN K N) (kOf p) t) (ampOf K N p xs))
    (hD : DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
      (dataEmb N (qOf N) (AncW K N p) * U₀) ((1 / 2 : ℝ) ^ p)) :
    GradedWitness N U₀ ((1 / 2 : ℝ) ^ p) :=
  ⟨qOf N, AncW K N p, TG (Fin (qOf N)) (wN K N) (kOf p) t, cAmp cs, ampOf K N p xs,
    le_two_pow_qOf N, hU, hD⟩

/-- **The returned circuit is sound**: an amplified selection circuit whose logical unitary is
`ampOf K N p xs`, satisfying the bounds of Eqs. (5)–(7) at `ℓ = p` with constant `C`, with
full-output diamond error at most `2^{−p}` for every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`. -/
def Sound (C : ℝ) {N : ℕ} (p : ℕ) (M U₀ : Matrix (Fin N) (Fin N) ℂ)
    (xs : ℕ → K.Desc (Fin (qOf N))) : Prop :=
  ∃ (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t))
    (hU : Implements (cAmp cs) (EG (Fin (qOf N)) (wN K N) (kOf p) t) (ampOf K N p xs))
    (hD : DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
      (dataEmb N (qOf N) (AncW K N p) * U₀) ((1 / 2 : ℝ) ^ p)),
    SimBounds C p (witOf K U₀ xs t cs hU hD) ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
        (dataEmb N (qOf N) (AncW K N p) * U) ((1 / 2 : ℝ) ^ p)

/-- **The initial target** has norm at most `2s` and is within `2s · 4ρ` of `2s Ū`. -/
lemma initT_spec {N : ℕ} (p : ℕ) {ct : ℝ}
    (hct1 : (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ct) (hct2 : ct ≤ 2 * sAmp)
    {M U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hMU : ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) :
    ‖initT p ct M‖ ≤ 2 * sAmp ∧
      ‖initT p ct M - ((2 * sAmp : ℝ) : ℂ) • padUnit (qOf N) U‖ ≤
        2 * sAmp * (4 * (2⁻¹ : ℝ) ^ (p + 6)) := by
  have hNq : N ≤ 2 ^ qOf N := le_two_pow_qOf N
  have hρ' : (1 / 2 : ℝ) ^ (p + 6) = (2⁻¹ : ℝ) ^ (p + 6) := by norm_num
  have hρ0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (p + 6) := by positivity
  have hρ1 : (2⁻¹ : ℝ) ^ (p + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hUbu := padUnit_mem_unitaryGroup (k := qOf N) hNq hU
  have hUb1 : (padUnit (qOf N) U)ᴴ * padUnit (qOf N) U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hUbu
    rwa [star_eq_conjTranspose] at this
  have hclose : ‖padUnit (qOf N) M - padUnit (qOf N) U‖ ≤ (2⁻¹ : ℝ) ^ (p + 6) :=
    (norm_padUnit_sub_le hNq M U).trans (hρ' ▸ hMU)
  exact init_target hUb1 hρ0 hρ1 sAmp_pos hct1 hct2 hclose

lemma witOf_width {N p : ℕ} (U₀ : Matrix (Fin N) (Fin N) ℂ) (xs : ℕ → K.Desc (Fin (qOf N)))
    (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t))
    (hU : Implements (cAmp cs) (EG (Fin (qOf N)) (wN K N) (kOf p) t) (ampOf K N p xs))
    (hD : DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
      (dataEmb N (qOf N) (AncW K N p) * U₀) ((1 / 2 : ℝ) ^ p)) :
    (witOf K U₀ xs t cs hU hD).width = qOf N + (wN K N + (kOf p + 2 + 3)) +
      (t + (kOf p + 4 + (wN K N + kOf p + 4))) := by
  simp only [witOf, GradedWitness.width, AncW, wN, TG, Pers, Tmp, Fintype.card_sum, Fintype.card_fin,
    length_restW]

/-- **Soundness at a specified selection circuit**: for the selection circuit `cs` on `t`
temporaries, its amplified word `cAmp cs` implements `ampOf K N p xs`, is within `2^{−p}` of `U₀`,
satisfies the three bounds of Eqs. (5)–(7) at `ℓ = p` with constant `C`, and has full-output
error at most `2^{−p}` for every unitary `U` with `‖M − U‖ ≤ 2^{−p−6}`. `Sound` is its existential
form (`sound_of_soundAt`). -/
def SoundAt (C : ℝ) {N : ℕ} (p : ℕ) (M U₀ : Matrix (Fin N) (Fin N) ℂ)
    (xs : ℕ → K.Desc (Fin (qOf N))) (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t)) : Prop :=
  ∃ (hU : Implements (cAmp cs) (EG (Fin (qOf N)) (wN K N) (kOf p) t) (ampOf K N p xs))
    (hD : DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
      (dataEmb N (qOf N) (AncW K N p) * U₀) ((1 / 2 : ℝ) ^ p)),
    SimBounds C p (witOf K U₀ xs t cs hU hD) ∧
    ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
        (dataEmb N (qOf N) (AncW K N p) * U) ((1 / 2 : ℝ) ^ p)

/-- Soundness at a specified circuit gives the existential form. -/
theorem sound_of_soundAt {C : ℝ} {N p : ℕ} {M U₀ : Matrix (Fin N) (Fin N) ℂ}
    {xs : ℕ → K.Desc (Fin (qOf N))} {t : ℕ} {cs : Circ (SelW K N p ⊕ Fin t)}
    (h : SoundAt K C p M U₀ xs t cs) : Sound K C p M U₀ xs :=
  ⟨t, cs, h⟩

/-- **Soundness for a specified selection circuit** (Section 9, Theorem 2.2). Assume `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary. Let `cs` be any
elementary circuit on the wires of the selection and `t` temporaries that implements the coherent
selection with modes of the programs `xs (progIdx y)` and meets the selection bounds of `K`
(Eqs. (42)–(43) with the constant `K.C`). For a scale `c̃ ∈ [(1 − ρ) 2s, 2s]` and programs
accepted along the residual chain started at `initT p c̃ M`, its amplified word `cAmp cs` is sound
at `cs` (`SoundAt`) with the constant `Upper.Kup`. The selection `hsel` enters only through that
constant. -/
theorem soundAt_of_accepted (hsel : Round.SelectFor K) {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : 1 ≤ p)
    {ct : ℝ} (hct1 : (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ct) (hct2 : ct ≤ 2 * sAmp)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (xs : ℕ → K.Desc (Fin (qOf N)))
    (hacc : Accepted K N p (initT p ct M) xs)
    (t : ℕ) (cs : Circ (SelW K N p ⊕ Fin t)) (hel : cs.Elem)
    (himp : Implements cs (cleanEmb (SelW K N p) (Fin t))
      (modeSelect (L := kOf p + 1) fun y => K.unit (xs (progIdx y))))
    (htof : (cs.tofCount : ℝ) ≤ K.C *
      (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))))
    (hwid : (Fintype.card (SelW K N p ⊕ Fin t) : ℝ) ≤ K.C *
      (2 ^ Fintype.card (Fin (qOf N)) * Real.sqrt (2 ^ (kOf p + 1))))
    (hops : ((t + cs.opCount : ℕ) : ℝ) ≤ K.C *
      (((2 : ℝ) ^ Fintype.card (Fin (qOf N))) ^ 2 * 2 ^ (kOf p + 1) /
       Real.logb 2 (2 + 2 ^ Fintype.card (Fin (qOf N)) * 2 ^ (kOf p + 1)))) :
    SoundAt K (Kup (K.toScheme hsel)) p M U₀ xs t cs := by
  have hNq : N ≤ 2 ^ qOf N := le_two_pow_qOf N
  have hP : p + 3 ≤ 2 ^ (kOf p + 1) := le_two_pow_kOf p
  have hV := implements_cV (t := t) himp
  have hVu := hV.mem_unitaryGroup (cleanEmb_isometry _ _)
  have hV1 := (Matrix.mem_unitaryGroup_iff').1 hVu
  have hV2 := (Matrix.mem_unitaryGroup_iff).1 hVu
  rw [star_eq_conjTranspose] at hV1 hV2
  have hJ : (Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)))ᴴ *
      Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)) = 1 :=
    conjTranspose_bemb_mul_bemb jt_tz_injective
  have hblk : (Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)))ᴴ *
      Vop (D := Fin (qOf N)) (w := wN K N) (k := kOf p) (fun y => K.unit (xs (progIdx y))) *
      Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)) =
      ∑ j ∈ Finset.range (2 ^ (kOf p + 1)), ((2⁻¹ : ℂ) ^ (j + 1)) • progBlock (K.unit (xs j)) :=
    clean_block (fun j => K.unit (xs j))
  have hB : ∀ j < 2 ^ (kOf p + 1), ‖progBlock (K.unit (xs j)) -
      resid (initT p ct M) (fun i => progBlock (K.unit (xs i))) j‖ ≤ cRad / 4 := hacc
  have hPn : ‖padIso N (qOf N)‖ ≤ 1 := norm_bemb_le_one (binEnc_inj hNq)
  have hdiam : ∀ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ‖M - U‖ ≤ (1 / 2 : ℝ) ^ (p + 6) →
      DiamondLE (ampOf K N p xs * dataEmb N (qOf N) (AncW K N p))
        (dataEmb N (qOf N) (AncW K N p) * U) ((1 / 2 : ℝ) ^ p) := by
    intro U hU hMU
    have hUbu := padUnit_mem_unitaryGroup (k := qOf N) hNq hU
    have hUb1 := (Matrix.mem_unitaryGroup_iff').1 hUbu
    have hUb2 := (Matrix.mem_unitaryGroup_iff).1 hUbu
    rw [star_eq_conjTranspose] at hUb1 hUb2
    have hi := (initT_spec (N := N) p hct1 hct2 hU hMU).2
    have hdia := precision_diamond hV1 hV2 hJ hUb1 hUb2 hP hi hB hblk
    have hdia2 := Precision.DiamondLE.mul_right hdia hPn
    have e1 : ampOf K N p xs * dataEmb N (qOf N) (AncW K N p) =
        ampOf K N p xs * Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)) *
          padIso N (qOf N) := by
      rw [Matrix.mul_assoc]
      exact congrArg _ (dataEmb_eq N (qOf N) (wN K N) (kOf p))
    have e2 : dataEmb N (qOf N) (AncW K N p) * U =
        Jt (D := Fin (qOf N)) (w := wN K N) (tz (k := kOf p)) * padUnit (qOf N) U *
          padIso N (qOf N) := by
      rw [dataEmb_eq N (qOf N) (wN K N) (kOf p), Matrix.mul_assoc, Matrix.mul_assoc,
        padUnit_mul_padIso hNq]
    rw [e1, e2]
    exact hdia2.mono (by
      have : (1 / 2 : ℝ) ^ p = (2⁻¹ : ℝ) ^ p := by norm_num
      rw [this]
      have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ p := by positivity
      linarith)
  have hU : Implements (cAmp cs) (EG (Fin (qOf N)) (wN K N) (kOf p) t) (ampOf K N p xs) :=
    implements_cAmp himp
  refine ⟨hU, hdiam U₀ hU₀ hM₀, ?_, hdiam⟩
  exact simBounds_of_costs (K.toScheme hsel) hN hp _ (elem_cAmp hel)
    ⟨kOf p, t, cs, rfl, rfl, rfl, htof, hwid, hops, witOf_width K U₀ xs t cs hU _,
      GradedWitness.prepCount_le_width _⟩

/-- **Soundness of the returned circuit** (Section 9, Theorem 2.2): for `N ≥ 2`, `p ≥ 1` and `M` within `ρ = 2^{−p−6}` of a unitary and a scale
`c̃ ∈ [(1 − ρ) 2s, 2s]` and programs accepted along the residual chain started at
`initT p c̃ M`, the selection of `K` gives a circuit with logical unitary `ampOf K N p xs` meeting
the bounds of Eqs. (5)–(7) at `ℓ = p` and full-output error at most `2^{−p}` for every compatible
unitary (`soundAt_of_accepted` at the selection circuit given by `hsel`). -/
theorem sound_of_accepted (hsel : Round.SelectFor K) {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (hp : 1 ≤ p)
    {ct : ℝ} (hct1 : (1 - (2⁻¹ : ℝ) ^ (p + 6)) * (2 * sAmp) ≤ ct) (hct2 : ct ≤ 2 * sAmp)
    {M U₀ : Matrix (Fin N) (Fin N) ℂ} (hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hM₀ : ‖M - U₀‖ ≤ (1 / 2 : ℝ) ^ (p + 6)) (xs : ℕ → K.Desc (Fin (qOf N)))
    (hacc : Accepted K N p (initT p ct M) xs) :
    Sound K (Kup (K.toScheme hsel)) p M U₀ xs := by
  have hD : 4095 ≤ Fintype.card (Fin (qOf N)) := by
    rw [Fintype.card_fin, qOf]
    exact le_max_left _ _
  obtain ⟨t, cs, hel, himp, htof, hwid, hops⟩ :=
    hsel (Fin (qOf N)) hD (kOf p + 1) (fun y => xs (progIdx y))
  exact sound_of_soundAt K (soundAt_of_accepted K hsel hN hp hct1 hct2 hU₀ hM₀ xs hacc t cs hel
    himp htof hwid hops)

end Algo

end Graded
