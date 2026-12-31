import GradedSynthesis.Semantics.SelTeleport

/-!
# Corrections bilinear in fed indicators (large leaf)

At the large leaf of the construction with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md)
the caller-label indicators are computed once per node invocation and *fed* to the calls on two
families of wires: `zi c` (the column part of the external label, never decoded jointly with
anything) and `g a` (the decoded part), together with one mode wire `wa` read directly. A selected
module of the call has the matrix

  `Q(z) = Σ_{c,a} z(zi c) z(g a) · Q_{c,a}(z wa)`,

bilinear in the indicator wires. Every correction bit of a teleportation through the module is a
`ZMod 2`-linear function of `Q(z)`, hence of the same bilinear form; it is loaded into a clean
wire `t` by the *bilinear load* `bload` (for each column value `c`: two parity loads from the `g`
indicators into the clean wires `s`, `s2`, one Toffoli reading the mode, one Toffoli
`t ⊕= z(zi c) ∧ s`, and the uncomputation; three Toffolis per column value).

Nothing here assumes that the indicator wires hold one-hot values: all identities hold for every
input with clean load wires `s, s2, t`. In particular a call built from these corrections is valid
for every value of its label (`RecordsAre.teleportBilin`).
-/

open Matrix

namespace Graded

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
variable {Cz Ch : Type*} [Fintype Cz] [DecidableEq Cz] [Fintype Ch] [DecidableEq Ch]

/-- The wires of a bilinear load: column indicators, decoded indicators, the mode wire, two
clean scratch wires and the clean load wire. -/
structure BWires (ι Cz Ch : Type*) where
  zi : Cz → ι
  g : Ch → ι
  wa : ι
  s : ι
  s2 : ι
  t : ι

/-- Distinctness of the wires of a bilinear load. -/
structure BWires.Ok (B : BWires ι Cz Ch) : Prop where
  zi_s : ∀ c, B.zi c ≠ B.s
  zi_s2 : ∀ c, B.zi c ≠ B.s2
  zi_t : ∀ c, B.zi c ≠ B.t
  g_s : ∀ a, B.g a ≠ B.s
  g_s2 : ∀ a, B.g a ≠ B.s2
  g_t : ∀ a, B.g a ≠ B.t
  wa_s : B.wa ≠ B.s
  wa_s2 : B.wa ≠ B.s2
  wa_t : B.wa ≠ B.t
  s_s2 : B.s ≠ B.s2
  s_t : B.s ≠ B.t
  s2_t : B.s2 ≠ B.t
  zi_g : ∀ c a, B.zi c ≠ B.g a
  zi_wa : ∀ c, B.zi c ≠ B.wa

namespace Circ

/-- CNOTs from the indicators `g a` with `f a` into `t`. -/
noncomputable def gLoad (g : Ch → ι) (f : Ch → Bool) (t : ι) : List (Gate ι) :=
  (((Finset.univ.toList : List Ch).filter f).map g).map fun c => Gate.cnot c t

/-- The computation part of one column block: the decoded sum at mode `0` into `s`, the mode
difference into `s2`, and the mode correction. -/
noncomputable def bcomp (B : BWires ι Cz Ch) (f : Cz → Ch → Bool → Bool) (c : Cz) : List (Gate ι) :=
  gLoad B.g (fun a => f c a false) B.s ++ gLoad B.g (fun a => xor (f c a false) (f c a true)) B.s2 ++
    [Gate.toffoli B.wa B.s2 B.s]

/-- One column block: `t ⊕= z(zi c) ∧ Σ_a z(g a) f c a (z wa)`. -/
noncomputable def bload1 (B : BWires ι Cz Ch) (f : Cz → Ch → Bool → Bool) (c : Cz) : List (Gate ι) :=
  bcomp B f c ++ [Gate.toffoli (B.zi c) B.s B.t] ++ (bcomp B f c).reverse

/-- **The bilinear load.** -/
noncomputable def bload (B : BWires ι Cz Ch) (f : Cz → Ch → Bool → Bool) : List (Gate ι) :=
  (Finset.univ.toList : List Cz).flatMap (bload1 B f)

/-- A load–diagonal–unload block. -/
def bblock (L mid : List (Gate ι)) : List (Gate ι) := L ++ mid ++ L.reverse

end Circ

/-- The bilinear value `Σ_{c,a} z(zi c) z(g a) f c a (z wa)` (mod 2). -/
def bval (B : BWires ι Cz Ch) (f : Cz → Ch → Bool → Bool) (z : Bits ι) : ZMod 2 :=
  ∑ c, ∑ a, bv (z (B.zi c)) * bv (z (B.g a)) * bv (f c a (z B.wa))

section Load

open Circ

lemma bv_xorList (z : Bits ι) (cs : List ι) : bv (xorList z cs) = (cs.map fun c => bv (z c)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [xorList, bv_xor, ← ih]

lemma list_sum_filter_map (l : List Ch) (f : Ch → Bool) (w : Ch → ZMod 2) :
    ((l.filter f).map w).sum = (l.map fun a => bv (f a) * w a).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : f a
    · simp [List.filter_cons, ha, ih]
    · simp [List.filter_cons, ha, ih]

lemma sum_filter_map_bv (f : Ch → Bool) (w : Ch → ZMod 2) :
    ((((Finset.univ.toList : List Ch).filter f).map w)).sum = ∑ a, bv (f a) * w a := by
  rw [list_sum_filter_map, Finset.sum_map_toList]

/-- **A parity load from the indicators** XORs `Σ_a f(a) z(g a)` into `t`. -/
lemma listFn_gLoad (g : Ch → ι) (f : Ch → Bool) (t : ι) (hgt : ∀ a, g a ≠ t) (z : Bits ι) :
    listFn (gLoad g f t) z =
      Function.update z t (xor (z t) (decide ((∑ a, bv (f a) * bv (z (g a))) = 1))) := by
  unfold gLoad
  rw [listFn_cnots_into _ t (by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨a, _, rfl⟩ := hc; exact hgt a)]
  congr 2
  apply bv_inj
  rw [bv_xorList, bv_decide_eq_one, List.map_map]
  exact sum_filter_map_bv f (fun a => bv (z (g a)))

lemma gLoad_classical (g : Ch → ι) (f : Ch → Bool) (t : ι) : ∀ x ∈ gLoad g f t, Classical x := by
  intro x hx
  simp only [gLoad, List.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  trivial

lemma frame_gLoad (g : Ch → ι) (f : Ch → Bool) (t : ι) :
    Frame (gLoad g f t) (fun w => (∃ a, g a = w) ∨ w = t) := by
  intro x hx w hw
  simp only [gLoad, List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨a, _, rfl⟩ := hc
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr rfl

variable (B : BWires ι Cz Ch) (hB : B.Ok)
include hB

/-- The wires touched by the computation part of a column block. -/
def BWires.CW (B : BWires ι Cz Ch) (w : ι) : Prop := (∃ a, B.g a = w) ∨ w = B.wa ∨ w = B.s ∨ w = B.s2

lemma frame_bcomp (f : Cz → Ch → Bool → Bool) (c : Cz) : Frame (bcomp B f c) B.CW := by
  unfold bcomp
  refine Frame.append (Frame.append ?_ ?_) ?_
  · exact (frame_gLoad _ _ _).mono fun w hw => by
      rcases hw with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl rfl))
  · exact (frame_gLoad _ _ _).mono fun w hw => by
      rcases hw with h | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr rfl))
  · intro x hx w hw
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

omit hB in
lemma bcomp_classical (f : Cz → Ch → Bool → Bool) (c : Cz) : ∀ x ∈ bcomp B f c, Classical x := by
  intro x hx
  simp only [bcomp, List.mem_append, List.mem_singleton] at hx
  rcases hx with (h | h) | rfl
  · exact gLoad_classical _ _ _ x h
  · exact gLoad_classical _ _ _ x h
  · trivial

/-- The value computed into `s` by the computation part of a column block. -/
lemma bcomp_s (f : Cz → Ch → Bool → Bool) (c : Cz) (z : Bits ι) (hs : z B.s = false)
    (hs2 : z B.s2 = false) :
    listFn (bcomp B f c) z B.s =
      decide ((∑ a, bv (z (B.g a)) * bv (f c a (z B.wa))) = 1) := by
  unfold bcomp
  simp only [listFn_append, Function.comp_apply]
  rw [listFn_gLoad _ _ _ hB.g_s, listFn_gLoad _ _ _ hB.g_s2]
  simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, tofFun]
  rw [if_neg (by rintro (h | h); exact hB.wa_s h; exact hB.s_s2.symm h), Function.update_self]
  simp only [Function.update_self, Function.update_of_ne hB.s_s2, Function.update_of_ne hB.wa_s2,
    Function.update_of_ne hB.wa_s, Function.update_of_ne hB.s_s2.symm, hs, hs2, Bool.false_xor]
  have hg2 : ∀ a, Function.update z B.s (decide ((∑ a, bv (f c a false) * bv (z (B.g a))) = 1))
      (B.g a) = z (B.g a) := fun a => Function.update_of_ne (hB.g_s a) _ _
  simp only [hg2]
  apply bv_inj
  rw [bv_xor, bv_and, bv_decide_eq_one, bv_decide_eq_one, bv_decide_eq_one]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [bv_xor]
  rcases zmod2_cases (bv (z (B.g a))) with h | h <;> rw [h] <;>
    cases z B.wa <;> cases f c a false <;> cases f c a true <;> decide

/-- **One column block** XORs `z(zi c) ∧ Σ_a z(g a) f c a (z wa)` into `t` and restores
everything else, for every input with clean scratch `s, s2`. -/
lemma listFn_bload1 (f : Cz → Ch → Bool → Bool) (c : Cz) (z : Bits ι) (hs : z B.s = false)
    (hs2 : z B.s2 = false) :
    listFn (bload1 B f c) z = Function.update z B.t (xor (z B.t)
      (decide (bv (z (B.zi c)) * (∑ a, bv (z (B.g a)) * bv (f c a (z B.wa))) = 1))) := by
  unfold bload1
  rw [listFn_append, listFn_append, Function.comp_apply, Function.comp_apply]
  set z1 := listFn (bcomp B f c) z with hz1
  have hF := frame_bcomp B hB f c
  have htC : ¬ B.CW B.t := by
    rintro (⟨a, ha⟩ | h | h | h)
    · exact hB.g_t a ha
    · exact hB.wa_t h.symm
    · exact hB.s_t h.symm
    · exact hB.s2_t h.symm
  have hziC : ¬ B.CW (B.zi c) := by
    rintro (⟨a, ha⟩ | h | h | h)
    · exact hB.zi_g c a ha.symm
    · exact hB.zi_wa c h
    · exact hB.zi_s c h
    · exact hB.zi_s2 c h
  have h1t : z1 B.t = z B.t := listFn_apply_of_frame hF z _ htC
  have h1z : z1 (B.zi c) = z (B.zi c) := listFn_apply_of_frame hF z _ hziC
  have h1s : z1 B.s = decide ((∑ a, bv (z (B.g a)) * bv (f c a (z B.wa))) = 1) :=
    bcomp_s B hB f c z hs hs2
  have hz2 : listFn [Gate.toffoli (B.zi c) B.s B.t] z1 =
      Function.update z1 B.t (xor (z1 B.t) (z1 (B.zi c) && z1 B.s)) := by
    simp only [listFn_cons, listFn_nil, Function.comp_apply, id, Gate.fn, tofFun]
    rw [if_neg (by rintro (h | h); exact hB.zi_t c h; exact hB.s_t h)]
  rw [hz2]
  funext v
  by_cases hv : B.CW v
  · rw [listFn_congr_of_frame hF.reverse _ z1 (fun w hw => Function.update_of_ne
      (fun h : w = B.t => htC (h ▸ hw)) _ _) v hv, hz1, listFn_reverse_apply,
      Function.update_of_ne (fun h : v = B.t => htC (h ▸ hv))]
  · rw [listFn_apply_of_frame hF.reverse _ v hv]
    by_cases hvt : v = B.t
    · subst hvt
      rw [Function.update_self, Function.update_self, h1t, h1z, h1s]
      congr 1
      apply bv_inj
      rw [bv_and, bv_decide_eq_one, bv_decide_eq_one]
    · rw [Function.update_of_ne hvt, Function.update_of_ne hvt, hz1,
        listFn_apply_of_frame hF _ v hv]

/-- **The bilinear load** XORs `bval` into `t`, for every input with clean scratch `s, s2`. -/
lemma listFn_bload (f : Cz → Ch → Bool → Bool) (z : Bits ι) (hs : z B.s = false)
    (hs2 : z B.s2 = false) :
    listFn (bload B f) z = Function.update z B.t (xor (z B.t) (decide (bval B f z = 1))) := by
  have key : ∀ (l : List Cz) (y : Bits ι), y B.s = false → y B.s2 = false →
      (∀ c, y (B.zi c) = z (B.zi c)) → (∀ a, y (B.g a) = z (B.g a)) → y B.wa = z B.wa →
      listFn (l.flatMap (bload1 B f)) y = Function.update y B.t (xor (y B.t)
        (decide ((l.map fun c => bv (z (B.zi c)) * ∑ a, bv (z (B.g a)) *
          bv (f c a (z B.wa))).sum = 1))) := by
    intro l
    induction l with
    | nil =>
      intro y _ _ _ _ _
      simp
    | cons c l ih =>
      intro y hys hys2 hyz hyg hyw
      rw [List.flatMap_cons, listFn_append, Function.comp_apply,
        listFn_bload1 B hB f c y hys hys2]
      rw [ih _ (by rw [Function.update_of_ne hB.s_t]; exact hys)
        (by rw [Function.update_of_ne hB.s2_t]; exact hys2)
        (fun c' => by rw [Function.update_of_ne (hB.zi_t c')]; exact hyz c')
        (fun a => by rw [Function.update_of_ne (hB.g_t a)]; exact hyg a)
        (by rw [Function.update_of_ne hB.wa_t]; exact hyw)]
      rw [Function.update_idem, Function.update_self]
      congr 1
      simp only [hyz, hyg, hyw]
      apply bv_inj
      rw [bv_xor, bv_xor, bv_xor, bv_decide_eq_one, bv_decide_eq_one, bv_decide_eq_one,
        List.map_cons, List.sum_cons]
      ring
  unfold bload
  rw [key _ z hs hs2 (fun _ => rfl) (fun _ => rfl) rfl, Finset.sum_map_toList]
  have e : (∑ c, bv (z (B.zi c)) * ∑ a, bv (z (B.g a)) * bv (f c a (z B.wa))) = bval B f z := by
    unfold bval
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [e]

omit hB in
lemma bload_classical (f : Cz → Ch → Bool → Bool) : ∀ x ∈ bload B f, Classical x := by
  intro x hx
  simp only [bload, bload1, List.mem_flatMap, List.mem_append, List.mem_singleton,
    List.mem_reverse] at hx
  obtain ⟨c, _, ((h | rfl) | h)⟩ := hx
  · exact bcomp_classical B f c x h
  · trivial
  · exact bcomp_classical B f c x h

omit hB in
/-- Non-Clifford cost of a bilinear load: three Toffolis per column value. -/
lemma cost_bload (f : Cz → Ch → Bool → Bool) :
    ((bload B f).map Gate.cost).sum = 3 * Fintype.card Cz := by
  have h1 : ∀ c, ((bload1 B f c).map Gate.cost).sum = 3 := by
    intro c
    have hg : ∀ (g : Ch → ι) (f' : Ch → Bool) (t : ι), ((gLoad g f' t).map Gate.cost).sum = 0 := by
      intro g f' t
      apply List.sum_eq_zero
      intro x hx
      simp only [gLoad, List.map_map, List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      rfl
    simp only [bload1, bcomp, List.map_append, List.sum_append, List.map_reverse,
      List.sum_reverse, hg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rfl
  unfold bload
  rw [sum_map_flatMap]
  simp only [h1, List.map_const', List.sum_replicate, Finset.length_toList, smul_eq_mul,
    Finset.card_univ]
  ring

end Load

/-! ### The bilinear selected module and its exact correction -/

section Corr

open Circ

variable (B : BWires ι Cz Ch)

/-- **The selected matrix** `Q(z) = Σ_{c,a} z(zi c) z(g a) Q_{c,a}(z wa)`. -/
def bQ (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (z : Bits ι) :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  ∑ c, ∑ a, (bv (z (B.zi c)) * bv (z (B.g a))) • Qca c a (z B.wa)

/-- The bilinearly selected module on the register `o`. -/
noncomputable def selQB (o : Fin m → ι) (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Op ι :=
  mono id fun z => sgn (zquad (bQ B Qca z) (z ∘ o))

/-- **The exact correction** for outcome `(u, v)` of a teleportation through the bilinearly
selected module: loaded `Z^{(Q+Qᵀ)u}`, then `X^u`, `Z^v`, and the loaded scalar sign. -/
noncomputable def Circ.bselCorr (o : Fin m → ι)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    List (Gate ι) :=
  ((List.finRange m).flatMap fun k =>
      bblock (bload B (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k))
        [Gate.cz B.t (o k)]) ++
    xReg o u ++ zReg o v ++
      bblock (bload B (fun c a w => decide (zquad (Qca c a w) u = 1))) [Gate.z B.t]

variable {B}

lemma bQ_congr (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) {z z' : Bits ι}
    (hzi : ∀ c, z (B.zi c) = z' (B.zi c)) (hg : ∀ a, z (B.g a) = z' (B.g a))
    (hw : z B.wa = z' B.wa) : bQ B Qca z = bQ B Qca z' := by
  unfold bQ
  simp only [hzi, hg, hw]

/-- The linear functional `M ↦ ((M + Mᵀ) u)_k`. -/
def linK (u : Bits (Fin m)) (k : Fin m) : Matrix (Fin m) (Fin m) (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun M := ∑ j, (M + Mᵀ) k j * bv (u j)
  map_add' M N := by
    simp only [Matrix.add_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  map_smul' c M := by
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

/-- The linear functional `M ↦ uᵀ M u`. -/
def linQ (u : Bits (Fin m)) : Matrix (Fin m) (Fin m) (ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun M := zquad M u
  map_add' M N := by
    simp only [zquad, Circ.zbil, Matrix.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  map_smul' c M := by
    simp only [zquad, Circ.zbil, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma bval_lin (L : Matrix (Fin m) (Fin m) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (f : Cz → Ch → Bool → Bool)
    (hf : ∀ c a w, bv (f c a w) = L (Qca c a w)) (z : Bits ι) :
    bval B f z = L (bQ B Qca z) := by
  unfold bval bQ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, hf]

/-- The loaded bits are the bits of the selected matrix (linearity). -/
lemma bval_matVecBits (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Bits (Fin m)) (k : Fin m) (z : Bits ι) :
    bval B (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k) z =
      bv (matVecBits (bQ B Qca z + (bQ B Qca z)ᵀ) u k) := by
  rw [bval_lin (linK u k) Qca (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k)
    (fun c a w => bv_decide_eq_one _), matVecBits, bv_decide_eq_one]
  rfl

lemma bval_zquad (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Bits (Fin m)) (z : Bits ι) :
    bval B (fun c a w => decide (zquad (Qca c a w) u = 1)) z = zquad (bQ B Qca z) u := by
  rw [bval_lin (linQ u) Qca (fun c a w => decide (zquad (Qca c a w) u = 1))
    (fun c a w => bv_decide_eq_one _)]
  rfl

/-- Clean load wires. -/
def BClean (B : BWires ι Cz Ch) (z : Bits ι) : Prop :=
  z B.s = false ∧ z B.s2 = false ∧ z B.t = false

variable (hB : B.Ok)
include hB

omit hB in
lemma diag_cz (t w : ι) : Diag [Gate.cz t w] := fun g hg => by
  simp at hg; subst hg; exact ⟨rfl, rfl⟩

omit hB in
lemma diag_z (t : ι) : Diag [Gate.z t] := fun g hg => by
  simp at hg; subst hg; exact ⟨rfl, rfl⟩

omit hB in
lemma listFn_bblock (L mid : List (Gate ι)) (hL : ∀ g ∈ L, Classical g) (hmid : Diag mid) :
    listFn (bblock L mid) = id := by
  unfold bblock
  rw [listFn_append, listFn_append, listFn_diag hmid, Function.id_comp, listFn_reverse_comp]

omit hB in
lemma listPh_bblock (L mid : List (Gate ι)) (hL : ∀ g ∈ L, Classical g) (hmid : Diag mid)
    (z : Bits ι) : listPh (bblock L mid) z = listPh mid (listFn L z) := by
  have h := listOp_compute_phase_uncompute L mid hL hmid
  have hNoH : NoH (bblock L mid) := by
    intro g hg
    simp only [bblock, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact (hL g hg).isH
    · exact (hmid g hg).1
    · exact (classical_reverse hL g hg).isH
  rw [← bblock, listOp_eq_mono _ hNoH, listFn_bblock L mid hL hmid] at h
  have h' := congrFun (congrFun h z) z
  simpa using h'

lemma listPh_bblock_cz (f : Cz → Ch → Bool → Bool) (w : ι) (hwt : w ≠ B.t) (z : Bits ι)
    (hz : BClean B z) :
    listPh (bblock (bload B f) [Gate.cz B.t w]) z = sgn (bval B f z * bv (z w)) := by
  rw [listPh_bblock _ _ (bload_classical B f) (diag_cz _ _), listFn_bload B hB f z hz.1 hz.2.1]
  simp only [listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, czPhase_eq, Function.update_self,
    Function.update_of_ne hwt, hz.2.2, Bool.false_xor, bv_decide_eq_one]

lemma listPh_bblock_z (f : Cz → Ch → Bool → Bool) (z : Bits ι) (hz : BClean B z) :
    listPh (bblock (bload B f) [Gate.z B.t]) z = sgn (bval B f z) := by
  rw [listPh_bblock _ _ (bload_classical B f) (diag_z _), listFn_bload B hB f z hz.1 hz.2.1]
  simp only [listPh, Gate.fn, id, Gate.ph, mul_one, one_mul, phaseOn_neg_one,
    Function.update_self, hz.2.2, Bool.false_xor, bv_decide_eq_one]

omit hB in
lemma listFn_bselCorr {o : Fin m → ι} (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2))
    (u v : Bits (Fin m)) (ho : Function.Injective o) (z : Bits ι) :
    listFn (bselCorr B o Qca u v) z = regSet o (bxor (z ∘ o) u) z := by
  have hZ : ∀ (l : List (Fin m)), listFn (l.flatMap fun k =>
      bblock (bload B (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k))
        [Gate.cz B.t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, listFn_append, ih,
        listFn_bblock _ _ (bload_classical B _) (diag_cz _ _)]
      rfl
  unfold bselCorr
  simp only [listFn_append, hZ, listFn_bblock _ _ (bload_classical B _) (diag_z _),
    listFn_diag (zReg_diag o v), Function.comp_apply, id]
  exact listFn_xReg ho u z

/-- The phase of the bilinear correction along an input with clean load wires. -/
lemma listPh_bselCorr {o : Fin m → ι}
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m))
    (ho : Function.Injective o) (hot : ∀ k, o k ≠ B.t) (hos : ∀ k, o k ≠ B.s)
    (hos2 : ∀ k, o k ≠ B.s2) (hozi : ∀ k c, o k ≠ B.zi c) (hog : ∀ k a, o k ≠ B.g a)
    (howa : ∀ k, o k ≠ B.wa) (z : Bits ι) (hz : BClean B z) :
    listPh (bselCorr B o Qca u v) z =
      sgn (zdot (matVecBits (bQ B Qca z + (bQ B Qca z)ᵀ) u) (z ∘ o)) *
        sgn (zdot v (bxor (z ∘ o) u)) * sgn (zquad (bQ B Qca z) u) := by
  have hZ : ∀ (l : List (Fin m)) (y : Bits ι), BClean B y →
      listPh (l.flatMap fun k =>
        bblock (bload B (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k))
          [Gate.cz B.t (o k)]) y =
        sgn ((l.map fun k => bv (matVecBits (bQ B Qca y + (bQ B Qca y)ᵀ) u k) *
          bv (y (o k))).sum) := by
    intro l y hy
    induction l with
    | nil => simp [listPh]
    | cons k l ih =>
      rw [List.flatMap_cons, listPh_append,
        listFn_bblock _ _ (bload_classical B _) (diag_cz _ _), id, ih,
        listPh_bblock_cz hB _ _ (hot k) y hy, bval_matVecBits, List.map_cons, List.sum_cons,
        sgn_add]
      ring
  have hZfn : ∀ (l : List (Fin m)), listFn (l.flatMap fun k =>
      bblock (bload B (fun c a w => matVecBits (Qca c a w + (Qca c a w)ᵀ) u k))
        [Gate.cz B.t (o k)]) = id := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.flatMap_cons, listFn_append, ih,
        listFn_bblock _ _ (bload_classical B _) (diag_cz _ _)]
      rfl
  set y := regSet o (bxor (z ∘ o) u) z with hy
  have hy' : ∀ w, (¬ ∃ k, o k = w) → y w = z w := fun w hw => regSet_apply_of_not_mem _ _ _ hw
  have hyQ : bQ B Qca y = bQ B Qca z := bQ_congr Qca
    (fun c => hy' _ (by rintro ⟨k, hk⟩; exact hozi k c hk))
    (fun a => hy' _ (by rintro ⟨k, hk⟩; exact hog k a hk))
    (hy' _ (by rintro ⟨k, hk⟩; exact howa k hk))
  have hyc : BClean B y :=
    ⟨by rw [hy' _ (by rintro ⟨k, hk⟩; exact hos k hk)]; exact hz.1,
     by rw [hy' _ (by rintro ⟨k, hk⟩; exact hos2 k hk)]; exact hz.2.1,
     by rw [hy' _ (by rintro ⟨k, hk⟩; exact hot k hk)]; exact hz.2.2⟩
  have hyo : y ∘ o = bxor (z ∘ o) u := regSet_comp ho _ _
  unfold bselCorr
  rw [listPh_append, listPh_append, listPh_append]
  simp only [listFn_append, hZfn, Function.comp_apply, id]
  rw [listFn_xReg ho u z, ← hy, listFn_diag (zReg_diag o v), id,
    listPh_bblock_z hB _ y hyc, bval_zquad, hyQ, hZ _ z hz, listPh_zReg,
    listPh_classical _ (xReg_classical o u), hyo]
  have hsum : ((List.finRange m).map fun k =>
      bv (matVecBits (bQ B Qca z + (bQ B Qca z)ᵀ) u k) * bv (z (o k))).sum =
      zdot (matVecBits (bQ B Qca z + (bQ B Qca z)ᵀ) u) (z ∘ o) := by
    unfold zdot
    rw [Fin.sum_univ_def]
    rfl
  rw [hsum]
  ring

end Corr

/-! ### Teleportation through the bilinearly selected module -/

section Tele

open Circ

/-- Wire assumptions for a teleportation through a bilinearly selected module. -/
structure BTeleWires (a r o : Fin m → ι) (B : BWires ι Cz Ch) : Prop where
  ok : B.Ok
  ha : Function.Injective a
  hr : Function.Injective r
  ho : Function.Injective o
  har : ∀ i j, a i ≠ r j
  hao : ∀ i j, a i ≠ o j
  hro : ∀ i j, r i ≠ o j
  hzi : ∀ c k, B.zi c ≠ a k ∧ B.zi c ≠ r k ∧ B.zi c ≠ o k
  hg : ∀ x k, B.g x ≠ a k ∧ B.g x ≠ r k ∧ B.g x ≠ o k
  hwa : ∀ k, B.wa ≠ a k ∧ B.wa ≠ r k ∧ B.wa ≠ o k
  hs : ∀ k, B.s ≠ a k ∧ B.s ≠ r k ∧ B.s ≠ o k
  hs2 : ∀ k, B.s2 ≠ a k ∧ B.s2 ≠ r k ∧ B.s2 ≠ o k
  ht : ∀ k, B.t ≠ a k ∧ B.t ≠ r k ∧ B.t ≠ o k

variable {a r o : Fin m → ι} {B : BWires ι Cz Ch}

lemma bQ_regSet (W : BTeleWires a r o B) (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2))
    {n : Fin m → ι} (hn : ∀ k, (∀ c, B.zi c ≠ n k) ∧ (∀ x, B.g x ≠ n k) ∧ B.wa ≠ n k)
    (y : Bits (Fin m)) (z : Bits ι) : bQ B Qca (regSet n y z) = bQ B Qca z :=
  bQ_congr Qca (fun c => regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).1 c hk.symm))
    (fun x => regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).2.1 x hk.symm))
    (regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).2.2 hk.symm))

lemma bclean_regSet (W : BTeleWires a r o B) {n : Fin m → ι}
    (hn : ∀ k, B.s ≠ n k ∧ B.s2 ≠ n k ∧ B.t ≠ n k) (y : Bits (Fin m)) (z : Bits ι)
    (hz : BClean B z) : BClean B (regSet n y z) :=
  ⟨by rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).1 hk.symm)]; exact hz.1,
   by rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).2.1 hk.symm)]; exact hz.2.1,
   by rw [regSet_apply_of_not_mem _ _ _ (by rintro ⟨k, hk⟩; exact (hn k).2.2 hk.symm)]; exact hz.2.2⟩

lemma noH_bselCorr (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    NoH (Circ.bselCorr B o Qca u v) := by
  intro g hg
  simp only [Circ.bselCorr, Circ.bblock, List.mem_append, List.mem_flatMap, List.mem_reverse,
    List.mem_singleton] at hg
  rcases hg with (((⟨k, _, ((h | rfl) | h)⟩ | h) | h) | ((h | rfl) | h))
  · exact (bload_classical B _ g h).isH
  · rfl
  · exact (bload_classical B _ g h).isH
  · exact (xReg_classical o u g h).isH
  · exact (zReg_diag o v g h).1
  · exact (bload_classical B _ g h).isH
  · rfl
  · exact (bload_classical B _ g h).isH

/-- The exact bilinear correction. -/
lemma bselCorr_exact (W : BTeleWires a r o B)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*}
    (E : Matrix (Bits ι) K ℂ) (hE : ∀ z k, E z k ≠ 0 → BClean B z) (u v : Bits (Fin m)) :
    listOp (Circ.bselCorr B o Qca u v) * selQB B o Qca * moveXZ a o u v * E =
      selQB B o Qca * moveXZ a o bzero bzero * E := by
  rw [listOp_eq_mono _ (noH_bselCorr Qca u v)]
  unfold selQB moveXZ
  rw [mono_mul_mono, mono_mul_mono, mono_mul_mono]
  apply mono_mul_congr_supp
  intro z k hzk
  have hz := hE z k hzk
  set y := regSet o (bxor (z ∘ a) u) (regSet a bzero z) with hy
  have hyQ : bQ B Qca y = bQ B Qca z := by
    rw [hy, bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).2.2, fun x => (W.hg x k).2.2,
      (W.hwa k).2.2⟩), bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).1, fun x => (W.hg x k).1,
      (W.hwa k).1⟩)]
  have hyo : y ∘ o = bxor (z ∘ a) u := regSet_comp W.ho _ _
  have hyc : BClean B y := bclean_regSet W (fun k => ⟨(W.hs k).2.2, (W.hs2 k).2.2, (W.ht k).2.2⟩)
    _ _ (bclean_regSet W (fun k => ⟨(W.hs k).1, (W.hs2 k).1, (W.ht k).1⟩) _ _ hz)
  constructor
  · simp only [Function.comp_apply, id]
    rw [listFn_bselCorr Qca u v W.ho, ← hy, hyo, bxor_bxor_cancel, hy, regSet_regSet,
      bxor_zero_right]
  · simp only [Function.comp_apply, id]
    rw [listPh_bselCorr W.ok Qca u v W.ho (fun k h => (W.ht k).2.2 h.symm)
      (fun k h => (W.hs k).2.2 h.symm) (fun k h => (W.hs2 k).2.2 h.symm)
      (fun k c h => (W.hzi c k).2.2 h.symm) (fun k x h => (W.hg x k).2.2 h.symm)
      (fun k h => (W.hwa k).2.2 h.symm) y hyc, hyQ, hyo, bxor_bxor_cancel]
    set y0 := regSet o (bxor (z ∘ a) bzero) (regSet a bzero z) with hy0
    have hy0Q : bQ B Qca y0 = bQ B Qca z := by
      rw [hy0, bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).2.2, fun x => (W.hg x k).2.2,
        (W.hwa k).2.2⟩), bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).1, fun x => (W.hg x k).1,
        (W.hwa k).1⟩)]
    have hy0o : y0 ∘ o = z ∘ a := by rw [hy0, regSet_comp W.ho, bxor_zero_right]
    rw [hy0Q, hy0o, zdot_zero_left, sgn_zero, mul_one]
    have hp := zquad_bxor (bQ B Qca z) (bxor (z ∘ a) u) u
    rw [bxor_bxor_cancel] at hp
    rw [hp, sgn_add, sgn_add]
    have h2 := sgn_mul_self (zdot v (z ∘ a))
    linear_combination (sgn (zquad (bQ B Qca z) (bxor (z ∘ a) u)) * sgn (zquad (bQ B Qca z) u) *
      sgn (zdot (matVecBits (bQ B Qca z + (bQ B Qca z)ᵀ) u) (bxor (z ∘ a) u))) * h2

lemma bellOp_comm_selQB (W : BTeleWires a r o B)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    bellOp a r u v * selQB B o Qca = selQB B o Qca * bellOp a r u v := by
  unfold bellOp selQB
  rw [mono_mul_mono, mono_mul_mono]
  apply mono_congr
  · intro z
    simp only [id, Function.comp_apply]
    rw [bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).2.1, fun x => (W.hg x k).2.1,
      (W.hwa k).2.1⟩), bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).1, fun x => (W.hg x k).1,
      (W.hwa k).1⟩), regSet_comp_of_disjoint W.hro, regSet_comp_of_disjoint W.hao]
    ring
  · intro _ _; rfl

/-- The move back after a bilinearly selected teleportation. -/
lemma move_selQB (W : BTeleWires a r o B)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*}
    (E : Matrix (Bits ι) K ℂ) (hE : zeroProj r o * E = E) :
    listOp (Circ.moveReg o a) * selQB B o Qca * moveXZ a o bzero bzero * E =
      selQB B a Qca * E := by
  have hoE : oZero o * E = E := by
    rw [← hE, ← Matrix.mul_assoc, oZero_mul_zeroProj]
  rw [listOp_moveReg W.ha W.ho W.hao, moveXZ_zero_eq]
  unfold selQB
  rw [mono_mul_mono, mono_mul_mono]
  conv_lhs => rw [← hoE]
  conv_rhs => rw [← hoE]
  unfold oZero
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mono_mul_mono, mono_mul_mono]
  congr 1
  apply mono_congr
  · intro z
    simp only [Function.comp_apply, id, mul_one]
    by_cases hz : z ∘ o = bzero
    · rw [if_pos hz, bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).2.2,
        fun x => (W.hg x k).2.2, (W.hwa k).2.2⟩), bQ_regSet W Qca (fun k => ⟨fun c => (W.hzi c k).1,
        fun x => (W.hg x k).1, (W.hwa k).1⟩), regSet_comp W.ho]
      ring
    · rw [if_neg hz]; simp
  · intro z hz
    have hzo : z ∘ o = bzero := by
      by_contra h; simp [h] at hz
    simp only [Function.comp_apply, id]
    exact moveBack_apply W.ha W.ho W.hao z (z ∘ a) hzo |>.trans (regSet_self W.ha z)

/-- **Teleportation through a bilinearly selected module** (Section 6.2, fed form). Teleporting
the register `a` through the resource of the selected module `D_{Q(z)}`, with bilinearly loaded
exact corrections, applies the selected module to `a`; all `2^{2m}` records have amplitude
`2^{-m}`, for every value of the indicator and mode wires. -/
theorem RecordsAre.teleportBilin (W : BTeleWires a r o B)
    (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) {K : Type*} [Fintype K]
    [DecidableEq K] {E : Matrix (Bits ι) K ℂ} (hE : zeroProj r o * E = E)
    (hclean : ∀ z k, E z k ≠ 0 → BClean B z) :
    RecordsAre (Circ.teleport a r o (Circ.bselCorr B o Qca))
      (selQB B o Qca * Circ.listOp (Circ.hReg r ++ Circ.cxReg r o) * E)
      (selQB B a Qca * E) 1 (teleWeights m) := by
  have h := RecordsAre.teleport' W.ha W.hr W.ho W.har W.hao W.hro
    (corr := Circ.bselCorr B o Qca) (selQB B o Qca) hE (fun u v => bellOp_comm_selQB W Qca u v)
    (fun u v => bselCorr_exact W Qca E hclean u v)
  apply h.congr_out
  rw [Matrix.mul_one, Matrix.mul_one, move_selQB W Qca E hE]

/-- Non-Clifford cost of the bilinear correction: `3 |Cz|` per loaded bit, `m + 1` bits, each
loaded and unloaded. -/
lemma cost_bselCorr (Qca : Cz → Ch → Bool → Matrix (Fin m) (Fin m) (ZMod 2)) (u v : Bits (Fin m)) :
    ((Circ.bselCorr B o Qca u v).map Gate.cost).sum = (m + 1) * (2 * (3 * Fintype.card Cz)) := by
  have hb : ∀ f : Cz → Ch → Bool → Bool, ∀ mid : List (Gate ι), (mid.map Gate.cost).sum = 0 →
      ((Circ.bblock (Circ.bload B f) mid).map Gate.cost).sum = 2 * (3 * Fintype.card Cz) := by
    intro f mid hmid
    simp only [Circ.bblock, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
      cost_bload, hmid]
    ring
  unfold Circ.bselCorr
  simp only [List.map_append, List.sum_append]
  rw [sum_map_flatMap]
  simp only [hb _ [Gate.cz B.t _] rfl, hb _ [Gate.z B.t] rfl, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  have hx : ((xReg o u).map Gate.cost).sum = 0 := by
    apply List.sum_eq_zero; intro c hc
    simp only [xReg, List.map_map, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc; rfl
  have hz : ((zReg o v).map Gate.cost).sum = 0 := by
    apply List.sum_eq_zero; intro c hc
    simp only [zReg, List.map_map, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc; rfl
  rw [hx, hz]
  ring

end Tele

end Graded
