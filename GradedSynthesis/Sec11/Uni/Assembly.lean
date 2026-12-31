import GradedSynthesis.Sec11.Uni.Block
import GradedSynthesis.Analysis.Amplifier

/-!
# Assembly of the uniform-precision circuit

This is the circuit of the construction with a cubic amplification step
(docs/CUBIC_CONSTRUCTION.md). From the fixed-accuracy family we build, on the wires
`G = Pers ⊕ Tmp`:

* `cV cf`: Hadamards on the coins, label computation, the label-selected program, label
  uncomputation, Hadamards. It implements `𝒱₀ = Hc · (∑_s |s⟩⟨s| ⊗ W_{q(s)}) · Hc` (the first-one
  selector of `Sec11/Uni/Coins.lean`); with the actual-adjoint family `cV ca` implements `𝒱₀ᴴ`.
* `cR`: the reflection `R = 1 - 2 J Jᴴ` about the clean subspace (all coins and work wires `0`).
* `ampC j`: `j` rounds of the cubic amplifier `𝒱_{i+1} = -𝒱_i R 𝒱_iᴴ R 𝒱_i`, forward and adjoint
  (the cubic amplification of `Analysis/Amplifier.lean`).

Accuracy (`amp_close`): the clean blocks satisfy `B_{i+1} = f(B_i)` with `f(B) = 3B - 4BBᴴB`
(`Bn_succ`), `f` is `15`-Lipschitz on contractions (`norm_cubicM_sub`) and maps the ideal block
`f^{i}(c/2) Ū` to `f^{i+1}(c/2) Ū` (`cubic_unitary`). After `k - 1` rounds the ideal block is
`Ū/2` (`cubic_iter_cAmp`), and the last round gives `‖𝒱_k J - J Ū‖ ≤ 8 · 15^{k-1} · e₀` for an
initial block error `e₀`.

Non-Clifford count (`tcount_ampC`): `T_j + T_R ≤ 3^j (T_0 + T_R)`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Graded

namespace Layout

/-- Adjoint of an intertwining unitary. -/
lemma conjTranspose_intertwine {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M : Matrix m m ℂ} (hM : M ∈ Matrix.unitaryGroup m ℂ) {E : Matrix m n ℂ}
    (hE : Eᴴ * E = 1) {Mc : Matrix n n ℂ} (h : M * E = E * Mc) : Mᴴ * E = E * Mcᴴ := by
  have hMM : Mᴴ * M = 1 := (Matrix.mem_unitaryGroup_iff').1 hM
  have hcc : Mcᴴ * Mc = 1 := by
    calc Mcᴴ * Mc = (E * Mc)ᴴ * (E * Mc) := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]
      _ = (M * E)ᴴ * (M * E) := by rw [h]
      _ = 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hMM, Matrix.one_mul, hE]
  have hcc' : Mc * Mcᴴ = 1 := mul_eq_one_comm.1 hcc
  calc Mᴴ * E = Mᴴ * E * (Mc * Mcᴴ) := by rw [hcc', Matrix.mul_one]
    _ = Mᴴ * (M * E) * Mcᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = E * Mcᴴ := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]

/-- A gate list acts unitarily. -/
lemma listOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (gs : List (Gate ι)) :
    Circ.listOp gs ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih g.op_mem_unitaryGroup

/-- Range projector of a basis embedding. -/
lemma bemb_mul_conjTranspose_apply {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    {g : n → m} (hg : Function.Injective g) (y y' : m) :
    (bemb g * (bemb g)ᴴ) y y' = if y = y' ∧ ∃ x, y = g x then 1 else 0 := by
  rw [bemb_mul_apply]
  by_cases h : ∃ x, y = g x
  · obtain ⟨x, rfl⟩ := h
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, conjTranspose_apply, bemb_apply]
      by_cases hy : g x = y'
      · subst hy
        rw [if_pos rfl, if_pos ⟨rfl, x, rfl⟩, star_one]
      · rw [if_neg (Ne.symm hy), star_zero, if_neg (fun h' => hy h'.1)]
    · intro b _ hb
      rw [if_neg (fun h' => hb (hg h').symm)]
    · simp
  · rw [if_neg (fun h' => h h'.2)]
    exact Finset.sum_eq_zero fun b _ => if_neg (fun h' => h ⟨b, h'⟩)

variable {k P L t : ℕ} {a : ℕ}

/-- The data wires of `Pers`. -/
def dataW : Fin k → Pers k P a := Sum.inr ∘ Sum.inl

lemma dataW_injective : Function.Injective (dataW : Fin k → Pers k P a) :=
  Sum.inr_injective.comp Sum.inl_injective

/-- The clean data embedding `J : Bits (Fin k) → Bits Pers`. -/
noncomputable def Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ := bemb (zeroExt dataW)

lemma Jd_eq : (Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ) =
    bemb (zeroExt (Sum.inr : Q k a → Pers k P a)) * ιQ := by
  unfold Jd ιQ
  rw [cleanEmb_eq, bemb_mul_bemb]
  congr 1
  funext x
  exact (zeroExt_zeroExt Sum.inr_injective Sum.inl_injective x).symm

lemma Jd_isometry :
    (Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)ᴴ *
      (Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ) = 1 :=
  conjTranspose_bemb_mul_bemb (zeroExt_injective dataW_injective)

/-- Coin `0`: the first tested wire. -/
def coin0 (hP : 2 ≤ P) : Pers k P a := Sum.inl ⟨0, by omega⟩

/-- The other tested wires: coins `1, …, P - 1` and the work wires. -/
def restR : List (Pers k P a) :=
  (List.finRange (P - 1)).map (fun i => Sum.inl ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩) ++
    (List.finRange a).map (Sum.inr ∘ Sum.inr)

lemma restR_length : (restR : List (Pers k P a)).length = P - 1 + a := by simp [restR]

lemma restR_ne_nil (hP : 2 ≤ P) : (restR : List (Pers k P a)) ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [restR_length, List.length_nil] at this
  omega

lemma tested_nodup (hP : 2 ≤ P) : (coin0 hP :: (restR : List (Pers k P a))).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp [restR, coin0]
  · rw [restR, List.nodup_append]
    refine ⟨?_, (List.nodup_finRange a).map (Sum.inr_injective.comp Sum.inr_injective), ?_⟩
    · apply (List.nodup_finRange _).map
      intro i j h
      simp only [Sum.inl.injEq, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := hy
      simp

/-- A persistent wire is tested exactly when it is not a data wire. -/
lemma mem_tested_iff (hP : 2 ≤ P) (v : Pers k P a) :
    v ∈ (coin0 hP :: (restR : List (Pers k P a))) ↔ ¬∃ j, dataW j = v := by
  rcases v with i | (j | w)
  · have hnd : ¬∃ j, (dataW j : Pers k P a) = Sum.inl i := by
      rintro ⟨j, hj⟩
      simp [dataW] at hj
    simp only [hnd, not_false_eq_true, iff_true]
    by_cases hi : (i : ℕ) = 0
    · refine List.mem_cons.2 (Or.inl ?_)
      exact congrArg Sum.inl (Fin.ext hi)
    · refine List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl (List.mem_map.2
        ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, List.mem_finRange _, ?_⟩))))
      exact congrArg Sum.inl (Fin.ext (by show (i : ℕ) - 1 + 1 = i; omega))
  · simp [restR, coin0, dataW]
  · simp [restR, coin0, dataW]

/-- The reflection about the clean subspace equals `1 - 2 J Jᴴ`. -/
lemma reflOp_eq_cleanRefl (hP : 2 ≤ P) :
    ReflGadget.reflOp (coin0 hP :: (restR : List (Pers k P a))) = cleanRefl Jd := by
  ext y y'
  rw [cleanRefl, Matrix.sub_apply, Matrix.smul_apply, Jd,
    bemb_mul_conjTranspose_apply (zeroExt_injective dataW_injective), Matrix.one_apply]
  simp only [ReflGadget.reflOp, mono_apply, id]
  have hrange : (∃ x, y = zeroExt dataW x) ↔
      (coin0 hP :: (restR : List (Pers k P a))).all (fun w => !y w) = true := by
    rw [List.all_eq_true]
    constructor
    · rintro ⟨x, rfl⟩ w hw
      rw [mem_tested_iff hP] at hw
      simp [zeroExt_apply_of_not_mem x w hw]
    · intro h
      refine ⟨y ∘ dataW, ?_⟩
      funext v
      by_cases hv : ∃ j, dataW j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [zeroExt_apply_image dataW_injective]; rfl
      · rw [zeroExt_apply_of_not_mem _ _ hv]
        have := h v ((mem_tested_iff hP v).2 hv)
        simpa using this
  by_cases hyy : y = y'
  · subst hyy
    by_cases hr : ∃ x, y = zeroExt dataW x
    · have hall := hrange.1 hr
      simp only [hr, hall, eq_self_iff_true, and_self, if_true, smul_eq_mul]
      norm_num
    · have hall : ¬ (coin0 hP :: (restR : List (Pers k P a))).all (fun w => !y w) = true :=
        fun h => hr (hrange.2 h)
      simp only [hr, hall, eq_self_iff_true, and_false, if_true, if_false, smul_eq_mul]
      norm_num
  · simp only [hyy, false_and, if_false, smul_eq_mul]
    norm_num

/-! ### Circuits -/

variable (k P L t a)

/-- The label gadget on `G`. -/
def cLab : Circ (G k P L t a) := (Circ.ofList (LabelGadget.gadget P L (Q k a))).map fLab

/-- Hadamards on the coins of `G`. -/
def cH : Circ (G k P L t a) := (Circ.ofList (Circ.hLayer coinWires)).map Sum.inl

/-- The reflection about the clean subspace on `G`. -/
def cR (hP : 2 ≤ P) : Circ (G k P L t a) :=
  (Circ.ofList (ReflGadget.gadget (coin0 hP) restR (restR_ne_nil hP))).map
    (fRefl restR restR_length)

/-- The global sign on `G`. -/
def cN (hP : 2 ≤ P) : Circ (G k P L t a) :=
  Circ.ofList (negGadget (Sum.inl (Sum.inl ⟨0, by omega⟩)))

variable {k P L t a}

/-- The combination circuit, given the selected-program circuit `cf`. -/
def cV (cf : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)) : Circ (G k P L t a) :=
  (cH k P L t a).seq (((cLab k P L t a).seq ((cf.map fFam).seq (cLab k P L t a))).seq
    (cH k P L t a))

/-- `j` rounds of the cubic amplifier: the forward circuit and the adjoint circuit. -/
def ampC (hP : 2 ≤ P) (cf ca : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)) :
    ℕ → Circ (G k P L t a) × Circ (G k P L t a)
  | 0 => (cV cf, cV ca)
  | j + 1 =>
    ((ampC hP cf ca j).1.seq ((cR k P L t a hP).seq ((ampC hP cf ca j).2.seq
        ((cR k P L t a hP).seq ((ampC hP cf ca j).1.seq (cN k P L t a hP))))),
      (ampC hP cf ca j).2.seq ((cR k P L t a hP).seq ((ampC hP cf ca j).1.seq
        ((cR k P L t a hP).seq ((ampC hP cf ca j).2.seq (cN k P L t a hP))))))

/-! ### Implementation of the pieces -/

/-- The clean embedding of `Pers` into `G`. -/
noncomputable abbrev Eg : Matrix (Bits (G k P L t a)) (Bits (Pers k P a)) ℂ :=
  bemb (zeroExt Sum.inl)

/-- The embedding of `Mid` into `G` (label persistent). -/
noncomputable abbrev Em : Matrix (Bits (G k P L t a)) (Bits (Mid k P L a)) ℂ :=
  bemb (zeroExt iMid)

lemma Eg_isometry :
    (Eg : Matrix (Bits (G k P L t a)) (Bits (Pers k P a)) ℂ)ᴴ *
      (Eg : Matrix (Bits (G k P L t a)) (Bits (Pers k P a)) ℂ) = 1 :=
  conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inl_injective)

lemma implements_cLab : Implements (cLab k P L t a) Em LC := by
  have h := (LabelGadget.gadget_implements (P := P) (L := L) (Q := Q k a)).map
    (wireCompat_lab (k := k) (t := t))
  rw [liftOp_id] at h
  exact h

lemma implements_cH : Implements (cH k P L t a) Eg Hc := by
  have h0 : Implements (Circ.ofList (Circ.hLayer (coinWires : List (Pers k P a))))
      (bemb (zeroExt (id : Pers k P a → Pers k P a))) Hc := by
    apply implements_of_recs (Circ.recs_ofList _)
    rw [bemb_zeroExt_id, Matrix.mul_one, Matrix.one_mul]
    rfl
  have h := h0.map (wireCompat_pers (k := k) (P := P) (L := L) (t := t) (a := a))
  rw [liftOp_id] at h
  exact h

lemma implements_cR (hP : 2 ≤ P) :
    Implements (cR k P L t a hP) Eg (cleanRefl Jd) := by
  have h0 := ReflGadget.gadget_implements (coin0 hP) (restR : List (Pers k P a))
    (restR_ne_nil hP) (tested_nodup hP)
  have h := h0.map (wireCompat_refl (L := L) (t := t) restR restR_length)
  rw [liftOp_id, reflOp_eq_cleanRefl hP] at h
  exact h

lemma implements_cN (hP : 2 ≤ P) : Implements (cN k P L t a hP) Eg (-1) :=
  negGadget_implements _ _

lemma Hc_conjTranspose : (Hc : Op (Pers k P a))ᴴ = Hc := by
  ext z z'
  rw [conjTranspose_apply, Hc, Circ.listOp_hLayer _ coinWires_nodup,
    Circ.listOp_hLayer _ coinWires_nodup]
  by_cases h : ∀ v, v ∉ (coinWires : List (Pers k P a)) → z v = z' v
  · rw [if_pos h, if_pos (fun v hv => (h v hv).symm), ← starRingEnd_apply, map_list_prod,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply, hadamardMat, Matrix.of_apply, starRingEnd_apply]
    rw [Bool.and_comm]
    split_ifs <;> simp [star_invSqrt2]
  · rw [if_neg h, if_neg (fun h' => h (fun v hv => (h' v hv).symm)), star_zero]

/-- The combination circuit implements `Hc · (selection over coins) · Hc` on `Pers`. -/
lemma implements_cV {W : Bits (Fin L) → Op (Q k a)} {cf : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)}
    (hcf : Implements cf (cleanEmb (Fin L ⊕ Q k a) (Fin t)) (selectOp W)) :
    Implements (cV (P := P) cf) Eg
      (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc) := by
  rw [cleanEmb_eq] at hcf
  have hF := hcf.map (wireCompat_fam (k := k) (P := P) (L := L) (t := t) (a := a))
  have hM := (implements_cLab (t := t)).seq (hF.seq (implements_cLab (t := t)))
  have hC := hM.cleanup (collapse W)
  rw [bemb_iMid_mul_bemb_inr] at hC
  exact (implements_cH (L := L) (t := t)).seq (hC.seq (implements_cH (L := L) (t := t)))

lemma selectOp_mem_unitaryGroup {W : Bits (Fin L) → Op (Q k a)}
    {cf : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)}
    (hcf : Implements cf (cleanEmb (Fin L ⊕ Q k a) (Fin t)) (selectOp W)) :
    selectOp W ∈ Matrix.unitaryGroup _ ℂ :=
  hcf.mem_unitaryGroup (cleanEmb_isometry _ _)

/-- The adjoint combination circuit implements the adjoint. -/
lemma implements_cVA {W : Bits (Fin L) → Op (Q k a)} {cf ca : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)}
    (hcf : Implements cf (cleanEmb (Fin L ⊕ Q k a) (Fin t)) (selectOp W))
    (hca : Implements ca (cleanEmb (Fin L ⊕ Q k a) (Fin t)) (selectOp W)ᴴ) :
    Implements (cV (P := P) ca) Eg
      (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc)ᴴ := by
  have hU := selectOp_mem_unitaryGroup hcf
  rw [cleanEmb_eq] at hca
  have hF := hca.map (wireCompat_fam (k := k) (P := P) (L := L) (t := t) (a := a))
  have hM := (implements_cLab (t := t)).seq (hF.seq (implements_cLab (t := t)))
  have hMid : LC * liftOp hFam (selectOp W)ᴴ * LC =
      (LC * liftOp hFam (selectOp W) * LC : Op (Mid k P L a))ᴴ := by
    rw [liftOp_conjTranspose hFam_injective, conjTranspose_mul, conjTranspose_mul,
      LC_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hUM : (LC * liftOp hFam (selectOp W) * LC : Op (Mid k P L a)) ∈
      Matrix.unitaryGroup _ ℂ :=
    mul_mem (mul_mem LC_mem_unitaryGroup (liftOp_mem_unitaryGroup hFam_injective hU))
      LC_mem_unitaryGroup
  have hEL : (bemb (zeroExt (Sum.inr : Pers k P a → Mid k P L a)))ᴴ *
      bemb (zeroExt (Sum.inr : Pers k P a → Mid k P L a)) = 1 :=
    conjTranspose_bemb_mul_bemb (zeroExt_injective Sum.inr_injective)
  have hC0 := conjTranspose_intertwine hUM hEL (collapse W)
  rw [← hMid] at hC0
  have hC := hM.cleanup hC0
  rw [bemb_iMid_mul_bemb_inr] at hC
  have key := (implements_cH (L := L) (t := t)).seq (hC.seq (implements_cH (L := L) (t := t)))
  have e : (Hc * selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))) * Hc)ᴴ =
      Hc * (selectOp (fun s : Bits (Fin P) => W (binEnc L (firstOne P s))))ᴴ * Hc := by
    rw [conjTranspose_mul, conjTranspose_mul, Hc_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact key

/-! ### The amplification rounds -/

/-- The logical unitaries of the amplification rounds: `𝒱_{j+1} = -𝒱_j R 𝒱_jᴴ R 𝒱_j`. -/
noncomputable def Vn (V₀ : Op (Pers k P a)) : ℕ → Op (Pers k P a)
  | 0 => V₀
  | j + 1 => ampWord (Vn V₀ j) Jd

lemma Vn_succ (V₀ : Op (Pers k P a)) (j : ℕ) : Vn V₀ (j + 1) = ampWord (Vn V₀ j) Jd := rfl

lemma Vn_mem_unitaryGroup {V₀ : Op (Pers k P a)} (hV : V₀ ∈ Matrix.unitaryGroup _ ℂ) (j : ℕ) :
    Vn V₀ j ∈ Matrix.unitaryGroup _ ℂ := by
  induction j with
  | zero => exact hV
  | succ j ih => exact ampWord_mem_unitaryGroup _ ih Jd Jd_isometry

lemma ampWord_conjTranspose (V : Op (Pers k P a)) :
    (ampWord V Jd)ᴴ = -(Vᴴ * cleanRefl Jd * V * cleanRefl Jd * Vᴴ) := by
  rw [ampWord, conjTranspose_neg]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, cleanRefl_conjTranspose,
    Matrix.mul_assoc]

/-- **The amplified circuits implement the rounds**, forward and adjoint. -/
theorem implements_ampC (hP : 2 ≤ P) {cf ca : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)}
    {V₀ : Op (Pers k P a)} (hf : Implements (cV (P := P) cf : Circ (G k P L t a)) Eg V₀)
    (ha : Implements (cV (P := P) ca : Circ (G k P L t a)) Eg V₀ᴴ) (j : ℕ) :
    Implements (ampC hP cf ca j).1 Eg (Vn V₀ j) ∧
      Implements (ampC hP cf ca j).2 Eg (Vn V₀ j)ᴴ := by
  induction j with
  | zero => exact ⟨hf, ha⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hR := implements_cR (k := k) (L := L) (t := t) (a := a) hP
    have hN := implements_cN (k := k) (L := L) (t := t) (a := a) hP
    simp only [ampC]
    refine ⟨?_, ?_⟩
    · have h := h1.seq (hR.seq (h2.seq (hR.seq (h1.seq hN))))
      convert h using 1
      rw [Vn_succ, ampWord]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.one_mul]
    · have h := h2.seq (hR.seq (h1.seq (hR.seq (h2.seq hN))))
      convert h using 1
      rw [Vn_succ, ampWord_conjTranspose]
      simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.one_mul]

/-! ### Accuracy of the rounds -/

/-- The clean block of round `j` on the data. -/
noncomputable def Bn (V₀ : Op (Pers k P a)) (j : ℕ) : Op (Fin k) := Jdᴴ * Vn V₀ j * Jd

lemma Bn_succ {V₀ : Op (Pers k P a)} (hV : V₀ ∈ Matrix.unitaryGroup _ ℂ) (j : ℕ) :
    Bn V₀ (j + 1) = cubicM (Bn V₀ j) := by
  have hU := Vn_mem_unitaryGroup hV j
  have hU1 : Vn V₀ j * (Vn V₀ j)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).1 hU
  have hU2 : (Vn V₀ j)ᴴ * Vn V₀ j = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  rw [Bn, Vn_succ, ampWord_block _ hU1 hU2 Jd Jd_isometry]
  rfl

lemma norm_Bn_le {V₀ : Op (Pers k P a)} (hV : V₀ ∈ Matrix.unitaryGroup _ ℂ) (j : ℕ) :
    ‖Bn V₀ j‖ ≤ 1 := by
  have hJ : ‖(Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)‖ ≤ 1 :=
    l2_opNorm_le_one_of_isometry Jd_isometry
  have hJh : ‖(Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)ᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hJ
  have hU := l2_opNorm_le_one_of_unitary (Vn_mem_unitaryGroup hV j)
  show ‖Jdᴴ * Vn V₀ j * Jd‖ ≤ 1
  calc ‖Jdᴴ * Vn V₀ j * Jd‖ ≤ ‖Jdᴴ * Vn V₀ j‖ * ‖(Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)ᴴ‖ * ‖Vn V₀ j‖) *
          ‖(Jd : Matrix (Bits (Pers k P a)) (Bits (Fin k)) ℂ)‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * 1) * 1 := by gcongr
    _ = 1 := by ring

/-- The cubic map `f(B) = 3B - 4BBᴴB` is `15`-Lipschitz on contractions. -/
lemma norm_cubicM_sub {n : Type*} [Fintype n] [DecidableEq n] {B B' : Matrix n n ℂ}
    (hB : ‖B‖ ≤ 1) (hB' : ‖B'‖ ≤ 1) : ‖cubicM B - cubicM B'‖ ≤ 15 * ‖B - B'‖ := by
  have e : cubicM B - cubicM B' = (3 : ℂ) • (B - B') -
      (4 : ℂ) • ((B - B') * Bᴴ * B + B' * (B - B')ᴴ * B + B' * B'ᴴ * (B - B')) := by
    simp only [cubicM, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_add]
    abel
  rw [e]
  have hBh : ‖Bᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB
  have hB'h : ‖B'ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB'
  have hDh : ‖(B - B')ᴴ‖ = ‖B - B'‖ := Matrix.l2_opNorm_conjTranspose _
  have t3 : ∀ X Y Z : Matrix n n ℂ, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hd0 : 0 ≤ ‖B - B'‖ := norm_nonneg _
  have h1 : ‖(B - B') * Bᴴ * B‖ ≤ ‖B - B'‖ := by
    refine (t3 _ _ _).trans ?_
    calc ‖B - B'‖ * ‖Bᴴ‖ * ‖B‖ ≤ ‖B - B'‖ * 1 * 1 := by gcongr
      _ = ‖B - B'‖ := by ring
  have h2 : ‖B' * (B - B')ᴴ * B‖ ≤ ‖B - B'‖ := by
    refine (t3 _ _ _).trans ?_
    rw [hDh]
    calc ‖B'‖ * ‖B - B'‖ * ‖B‖ ≤ 1 * ‖B - B'‖ * 1 := by gcongr
      _ = ‖B - B'‖ := by ring
  have h3 : ‖B' * B'ᴴ * (B - B')‖ ≤ ‖B - B'‖ := by
    refine (t3 _ _ _).trans ?_
    calc ‖B'‖ * ‖B'ᴴ‖ * ‖B - B'‖ ≤ 1 * 1 * ‖B - B'‖ := by gcongr
      _ = ‖B - B'‖ := by ring
  have hsum : ‖(B - B') * Bᴴ * B + B' * (B - B')ᴴ * B + B' * B'ᴴ * (B - B')‖ ≤
      3 * ‖B - B'‖ := by
    refine (norm_add_le _ _).trans ?_
    have := (norm_add_le ((B - B') * Bᴴ * B) (B' * (B - B')ᴴ * B)).trans (add_le_add h1 h2)
    linarith
  calc ‖(3 : ℂ) • (B - B') -
        (4 : ℂ) • ((B - B') * Bᴴ * B + B' * (B - B')ᴴ * B + B' * B'ᴴ * (B - B'))‖
      ≤ ‖(3 : ℂ) • (B - B')‖ +
        ‖(4 : ℂ) • ((B - B') * Bᴴ * B + B' * (B - B')ᴴ * B + B' * B'ᴴ * (B - B'))‖ :=
        norm_sub_le _ _
    _ = 3 * ‖B - B'‖ +
        4 * ‖(B - B') * Bᴴ * B + B' * (B - B')ᴴ * B + B' * B'ᴴ * (B - B')‖ := by
        rw [norm_smul, norm_smul]; norm_num
    _ ≤ 3 * ‖B - B'‖ + 4 * (3 * ‖B - B'‖) := by gcongr
    _ = 15 * ‖B - B'‖ := by ring

lemma norm_real_smul_le {Ub : Op (Fin k)} (hUb : Ub ∈ Matrix.unitaryGroup _ ℂ) {s : ℝ}
    (hs : |s| ≤ 1) : ‖((s : ℝ) : ℂ) • Ub‖ ≤ 1 := by
  have hU1 := l2_opNorm_le_one_of_unitary hUb
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |s| * ‖Ub‖ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

/-- The ideal amplitudes stay in `[-1, 1]`. -/
lemma abs_cubic_iter_cAmp_le (kk j : ℕ) : |cubic^[j] (cAmp kk / 2)| ≤ 1 := by
  rw [show cAmp kk / 2 = Real.sin (Real.pi / (2 * 3 ^ kk)) by unfold cAmp; ring, sin_iter]
  exact Real.abs_sin_le_one _

/-- **Error propagation through the rounds**: if the initial block is within `e₀` of
`(c/2) Ū`, the block of round `j` is within `15^j e₀` of `f^{j}(c/2) Ū`. -/
theorem block_rounds {kk : ℕ} {V₀ : Op (Pers k P a)} (hV : V₀ ∈ Matrix.unitaryGroup _ ℂ)
    {Ub : Op (Fin k)} (hUb : Ub ∈ Matrix.unitaryGroup _ ℂ) {e₀ : ℝ}
    (h0 : ‖Bn V₀ 0 - ((cAmp kk / 2 : ℝ) : ℂ) • Ub‖ ≤ e₀) (j : ℕ) :
    ‖Bn V₀ j - ((cubic^[j] (cAmp kk / 2) : ℝ) : ℂ) • Ub‖ ≤ 15 ^ j * e₀ := by
  induction j with
  | zero =>
    rw [Function.iterate_zero, id, pow_zero, one_mul]
    exact h0
  | succ j ih =>
    rw [Bn_succ hV, Function.iterate_succ_apply', ← cubic_unitary hUb]
    calc ‖cubicM (Bn V₀ j) - cubicM (((cubic^[j] (cAmp kk / 2) : ℝ) : ℂ) • Ub)‖
        ≤ 15 * ‖Bn V₀ j - ((cubic^[j] (cAmp kk / 2) : ℝ) : ℂ) • Ub‖ :=
          norm_cubicM_sub (norm_Bn_le hV j) (norm_real_smul_le hUb (abs_cubic_iter_cAmp_le kk j))
      _ ≤ 15 * (15 ^ j * e₀) := by gcongr
      _ = 15 ^ (j + 1) * e₀ := by ring

/-- **Accuracy after `k` rounds.** If the initial block is within `e₀` of `(c/2) Ū` with
`c = cAmp k`, and `15^{k-1} e₀ ≤ 1`, then `‖𝒱_k J - J Ū‖ ≤ 8 · 15^{k-1} e₀`. -/
theorem amp_close {kk : ℕ} (hkk : 1 ≤ kk) {V₀ : Op (Pers k P a)}
    (hV : V₀ ∈ Matrix.unitaryGroup _ ℂ) {Ub : Op (Fin k)} (hUb : Ub ∈ Matrix.unitaryGroup _ ℂ)
    {e₀ : ℝ} (h0 : ‖Bn V₀ 0 - ((cAmp kk / 2 : ℝ) : ℂ) • Ub‖ ≤ e₀)
    (he : 15 ^ (kk - 1) * e₀ ≤ 1) :
    ‖Vn V₀ kk * Jd - Jd * Ub‖ ≤ 8 * (15 ^ (kk - 1) * e₀) := by
  obtain ⟨m, rfl⟩ : ∃ m, kk = m + 1 := ⟨kk - 1, by omega⟩
  have hb := block_rounds hV hUb h0 m
  have h2 := (cubic_iter_cAmp (m + 1) hkk).2
  rw [Nat.add_sub_cancel] at h2 he ⊢
  rw [h2] at hb
  have hF : ‖Jdᴴ * Vn V₀ m * Jd - (1 / 2 : ℂ) • Ub‖ ≤ 15 ^ m * e₀ := by
    have e : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← e]
    exact hb
  rw [Vn_succ]
  exact ampWord_close (Vn V₀ m) (Vn_mem_unitaryGroup hV m) Jd Jd_isometry Ub hUb he hF

/-- The block of the combination unitary on the data. -/
lemma block_V (Ms : Bits (Fin P) → Op (Q k a)) :
    Jdᴴ * (Hc * selectOp Ms * Hc) * Jd = ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms s) * ιQ) := by
  have h := sandwich (k := k) (P := P) (a := a) Ms
  have e : ((1 / 2 : ℂ) ^ P) • (ιQᴴ * (∑ s, Ms s) * ιQ) =
      ιQᴴ * (((1 / 2 : ℂ) ^ P) • ∑ s, Ms s) * ιQ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, ← h, Jd_eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### Costs -/

lemma tcount_cH : (cH k P L t a).tcount = 0 := by
  rw [cH, Circ.tcount_map, Circ.tcount_hLayer]

lemma tcount_cLab : (cLab k P L t a).tcount ≤ 6 * P + 2 := by
  rw [cLab, Circ.tcount_map]
  exact LabelGadget.tcount_gadget

lemma tcount_cR (hP : 2 ≤ P) : (cR k P L t a hP).tcount ≤ 2 * (2 * (P - 1 + a) + 1) + 1 := by
  rw [cR, Circ.tcount_map]
  have h := ReflGadget.tcount_gadget (coin0 hP) (restR : List (Pers k P a)) (restR_ne_nil hP)
  have hl := restR_length (k := k) (P := P) (a := a)
  omega

lemma tcount_cN (hP : 2 ≤ P) : (cN k P L t a hP).tcount = 0 := tcount_negGadget _

lemma tcount_cV (cf : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)) :
    (cV (P := P) cf : Circ (G k P L t a)).tcount ≤ 2 * (6 * P + 2) + cf.tcount := by
  simp only [cV, Circ.tcount_seq, Circ.tcount_map, tcount_cH]
  have := tcount_cLab (k := k) (P := P) (L := L) (t := t) (a := a)
  omega

/-- **Non-Clifford count of the rounds**: `T_j + T_R ≤ 3^j (M + T_R)` when both combination
circuits cost at most `M`. -/
theorem tcount_ampC (hP : 2 ≤ P) (cf ca : Circ ((Fin L ⊕ Q k a) ⊕ Fin t)) (M : ℕ)
    (hf : (cV (P := P) cf : Circ (G k P L t a)).tcount ≤ M)
    (ha : (cV (P := P) ca : Circ (G k P L t a)).tcount ≤ M) (j : ℕ) :
    (ampC hP cf ca j).1.tcount + (cR k P L t a hP).tcount ≤
        3 ^ j * (M + (cR k P L t a hP).tcount) ∧
      (ampC hP cf ca j).2.tcount + (cR k P L t a hP).tcount ≤
        3 ^ j * (M + (cR k P L t a hP).tcount) := by
  induction j with
  | zero =>
    simp only [ampC, pow_zero, one_mul]
    constructor <;> omega
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [ampC, Circ.tcount_seq, tcount_cN]
    rw [show 3 ^ (j + 1) * (M + (cR k P L t a hP).tcount) =
      3 * (3 ^ j * (M + (cR k P L t a hP).tcount)) by ring]
    generalize 3 ^ j * (M + (cR k P L t a hP).tcount) = X at h1 h2 ⊢
    constructor <;> omega

/-- Number of wires of the assembled circuit. -/
lemma card_G : Fintype.card (G k P L t a) =
    (P + (k + a)) + ((L + t) + ((P + 1) + (P - 1 + a))) := by
  simp only [G, Pers, Q, D, Tmp, Fintype.card_sum, Fintype.card_fin]

end Layout

end Graded
