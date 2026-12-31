import GradedSynthesis.Supply.SlotsAll

/-!
# The compact packed supply on an abstract layout (Sections 6.3, 6.4 and 7.3)

One packed parent phase supplies the phase states of `H` triples (Proposition 6.3 with the bank of
Lemma 6.2), at any level of the recursion. Every register is placed on an abstract wire type `ι`,
and the matrices are arbitrary families.

* `Level.USup.ULay`: injective placements of the supply's registers (`Supply.Wires`, whose label
  is the outer label of `Lx` wires followed by `M` group indicators), of the bank's scratch, of the
  parent register of `2Rw` qubits, and of the binary group register (`g` bits) and binary entry
  register (`k` bits) of the invocation, with the disjointness used by the supply. `ULay.ofEmb`
  builds one from a single injective placement of all these registers.
* `ULay.bk`: the placement of the bank: event ports on the halves of the stored registers, group
  indicators on those of the supply, scratch on the bank's scratch.
* `ULay.dec`: the decoders of the group register into the group indicators and of the entry
  register into the entry indicators.
* `pSupG`: the decoders, the Hadamards on the `3H` slots, the supply with the packed consumption of
  the parent with an arbitrary correction `corr`, and the decoders reversed.
* `records_pSupG`: for any matrix family `G` and any slot family `gsl` read at any label wires `b`
  with `G x a s c = gsl c (z ∘ b c)` at the decoded group `a` and entry `s`, and a correction valid
  under a condition `P` that does not read the bank, the group indicators or the supply's own
  registers, the circuit takes the parent's pending state to the product, along any order of the
  `3H` slots, of the compact pending states, with the records `teleWeights (R w)` of the single
  packed consumption.
* `records_pCoreG`: the packed supply alone (without the decoders), on rows whose group and entry
  indicators are already one-hot, for instance when they are shared by several supplies.
* `records_pSupG_lab`: the same for the call label made of the outer label, the group register and
  the entry register, with `G x a s c = gsl c (x, encG⁻¹ a, enc⁻¹ s)`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

namespace USup

open Supply Parity Bank

lemma natAdd_ne_castAdd' {m n : ℕ} (a : Fin n) (b : Fin m) : Fin.natAdd m a ≠ Fin.castAdd n b := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- A property not reading `U` and not reading `V` does not read their union. -/
lemma indep_or {ι : Type*} {U V : ι → Prop} {α : Sort*} {θ : Bits ι → α} (hU : Indep U θ)
    (hV : Indep V θ) : Indep (fun v => U v ∨ V v) θ := by
  classical
  intro z z' hzz
  have h1 : θ z = θ (fun v => if U v then z' v else z v) := hU _ _ fun v hv => by simp [hv]
  have h2 : θ (fun v => if U v then z' v else z v) = θ z' := hV _ _ fun v hv => by
    by_cases hu : U v
    · simp [hu]
    · simp only [hu, if_false]
      exact hzz v (by rintro (h | h) <;> contradiction)
  exact h1.trans h2

/-! ### The layout -/

/-- **The registers of the compact packed supply on an abstract layout**: the supply's registers
(label: the outer label of `Lx` wires and `M` group indicators), the bank's scratch, the parent
register of `2Rw` qubits, the binary group register of `g` bits and the binary entry register of
`k` bits, with the disjointness used by the supply. -/
structure ULay (ι : Type*) (Lx M q H w Rb nA g k : ℕ) where
  /-- The supply's registers. -/
  W : Supply.Wires ι (Lx + M) q H w
  /-- The bank's scratch: tile ports, the two banks and the routing ancillas. -/
  f : PkS q H w Rb nA → ι
  /-- The parent register. -/
  r : Fin (Rb * w + Rb * w) → ι
  /-- The binary group register. -/
  gB : Fin g → ι
  /-- The binary entry register. -/
  eB : Fin k → ι
  /-- The scratch wires are distinct. -/
  f_inj : Function.Injective f
  /-- The parent wires are distinct. -/
  r_inj : Function.Injective r
  /-- The scratch avoids the supply's registers. -/
  f_W : ∀ s x, f s ≠ W.e x
  /-- The parent register avoids the supply's registers. -/
  r_W : ∀ i x, r i ≠ W.e x
  /-- The parent register avoids the scratch. -/
  r_f : ∀ i s, r i ≠ f s
  /-- The group register avoids the supply's registers. -/
  gB_W : ∀ j x, gB j ≠ W.e x
  /-- The group register avoids the parent register. -/
  gB_r : ∀ j i, gB j ≠ r i
  /-- The entry register avoids the supply's registers. -/
  eB_W : ∀ j x, eB j ≠ W.e x
  /-- The entry register avoids the parent register. -/
  eB_r : ∀ j i, eB j ≠ r i

/-- **All registers of the compact packed supply**: the supply's registers, the bank's scratch,
the parent register, the group register and the entry register. -/
abbrev UReg (Lx M q H w Rb nA g k : ℕ) : Type :=
  Reg (Lx + M) q H w ⊕ (PkS q H w Rb nA ⊕ (Fin (Rb * w + Rb * w) ⊕ (Fin g ⊕ Fin k)))

/-- The positions of the bank's wires: event ports on the two halves of the stored registers,
group indicators on the supply's group indicators, scratch on the scratch. -/
def bankLoc (Lx M q H w Rb nA : ℕ) : PkB M q H w Rb nA → Reg (Lx + M) q H w ⊕ PkS q H w Rb nA
  | .portA e i => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ((evE q H e).1, (evE q H e).2, Fin.castAdd w i))))))))
  | .portB e i => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ((evE q H e).1, (evE q H e).2, Fin.natAdd w i))))))))
  | .ind a => .inl (.inl (Fin.natAdd Lx a))
  | .tA t i => .inr (.inl (t, i))
  | .tB t i => .inr (.inr (.inl (t, i)))
  | .iL _ k' => k'.elim0
  | .iR _ k' => k'.elim0
  | .bL j i => .inr (.inr (.inr (.inl (j, i))))
  | .bR j i => .inr (.inr (.inr (.inr (.inl (j, i)))))
  | .anc n => .inr (.inr (.inr (.inr (.inr n))))

lemma bankLoc_injective (Lx M q H w Rb nA : ℕ) :
    Function.Injective (bankLoc Lx M q H w Rb nA) := by
  intro x y hxy
  cases x with
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | portA e i =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | portA e' i' =>
      simp only [bankLoc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      obtain rfl := evE_inj hxy.1 hxy.2.1
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val hxy.2.2)
      rfl
    | portB e' i' =>
      simp only [bankLoc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      exact absurd hxy.2.2 (castAdd_ne_natAdd _ _)
    | _ => simp [bankLoc] at hxy
  | portB e i =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | portA e' i' =>
      simp only [bankLoc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      exact absurd hxy.2.2.symm (castAdd_ne_natAdd _ _)
    | portB e' i' =>
      simp only [bankLoc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hxy
      obtain rfl := evE_inj hxy.1 hxy.2.1
      obtain rfl : i = i' := Fin.ext (by simpa using congrArg Fin.val hxy.2.2)
      rfl
    | _ => simp [bankLoc] at hxy
  | _ =>
    cases y with
    | iL _ k' => exact k'.elim0
    | iR _ k' => exact k'.elim0
    | _ => simp_all [bankLoc]

namespace ULay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb nA g k : ℕ}

/-- **A layout from one injective placement** of all registers of the supply. -/
def ofEmb (π : UReg Lx M q H w Rb nA g k → ι) (hπ : Function.Injective π) :
    ULay ι Lx M q H w Rb nA g k where
  W := ⟨fun x => π (.inl x), fun _ _ h => Sum.inl_injective (hπ h)⟩
  f := fun s => π (.inr (.inl s))
  r := fun i => π (.inr (.inr (.inl i)))
  gB := fun j => π (.inr (.inr (.inr (.inl j))))
  eB := fun j => π (.inr (.inr (.inr (.inr j))))
  f_inj := fun _ _ h => by simpa using hπ h
  r_inj := fun _ _ h => by simpa using hπ h
  f_W := fun _ _ h => by simpa using hπ h
  r_W := fun _ _ h => by simpa using hπ h
  r_f := fun _ _ h => by simpa using hπ h
  gB_W := fun _ _ h => by simpa using hπ h
  gB_r := fun _ _ h => by simpa using hπ h
  eB_W := fun _ _ h => by simpa using hπ h
  eB_r := fun _ _ h => by simpa using hπ h

section OfEmb

variable (π : UReg Lx M q H w Rb nA g k → ι) (hπ : Function.Injective π)

@[simp] lemma ofEmb_e (x : Reg (Lx + M) q H w) : (ofEmb π hπ).W.e x = π (.inl x) := rfl
@[simp] lemma ofEmb_f (s : PkS q H w Rb nA) : (ofEmb π hπ).f s = π (.inr (.inl s)) := rfl
@[simp] lemma ofEmb_r (i : Fin (Rb * w + Rb * w)) :
    (ofEmb π hπ).r i = π (.inr (.inr (.inl i))) := rfl
@[simp] lemma ofEmb_gB (j : Fin g) : (ofEmb π hπ).gB j = π (.inr (.inr (.inr (.inl j)))) := rfl
@[simp] lemma ofEmb_eB (j : Fin k) : (ofEmb π hπ).eB j = π (.inr (.inr (.inr (.inr j)))) := rfl

end OfEmb

variable (L : ULay ι Lx M q H w Rb nA g k)

/-- **The placement of the bank** (Lemma 6.2): event ports on the halves of the stored registers,
group indicators on the supply's group indicators, scratch on the bank's scratch. -/
def bk : PkB M q H w Rb nA → ι := Sum.elim L.W.e L.f ∘ bankLoc Lx M q H w Rb nA

lemma bk_injective : Function.Injective L.bk :=
  (Function.Injective.sumElim L.W.inj L.f_inj fun x s h => L.f_W s x h.symm).comp
    (bankLoc_injective Lx M q H w Rb nA)

lemma bk_portA (e : Fin (nEv q H)) (i : Fin w) :
    L.bk (BatchW.portA e i) = L.W.sW (evE q H e).1 (evE q H e).2 (Fin.castAdd w i) := rfl

lemma bk_portB (e : Fin (nEv q H)) (i : Fin w) :
    L.bk (BatchW.portB e i) = L.W.sW (evE q H e).1 (evE q H e).2 (Fin.natAdd w i) := rfl

lemma bk_ind (a : Fin M) : L.bk (BatchW.ind a) = L.W.indG a := rfl

/-- Every wire of the bank is a supply register or a scratch wire. -/
lemma bk_cases (x : PkB M q H w Rb nA) : (∃ y, L.bk x = L.W.e y) ∨ ∃ s, L.bk x = L.f s := by
  show (∃ y, Sum.elim L.W.e L.f (bankLoc Lx M q H w Rb nA x) = L.W.e y) ∨
    ∃ s, Sum.elim L.W.e L.f (bankLoc Lx M q H w Rb nA x) = L.f s
  generalize bankLoc Lx M q H w Rb nA x = u
  rcases u with y | s
  · exact Or.inl ⟨y, rfl⟩
  · exact Or.inr ⟨s, rfl⟩

/-- Every wire of the bank is a stored-register wire (a wire of the supply's own registers), a
group indicator or a scratch wire. -/
lemma bk_mem (x : PkB M q H w Rb nA) :
    L.W.Own (L.bk x) ∨ (∃ a, L.W.indG a = L.bk x) ∨ ∃ s, L.f s = L.bk x := by
  cases x with
  | portA e i => exact Or.inl ⟨_, rfl⟩
  | portB e i => exact Or.inl ⟨_, rfl⟩
  | ind a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => exact Or.inr (Or.inr ⟨_, rfl⟩)

/-- The bank's scratch avoids the supply's registers. -/
lemma bk_scr (b : PkB M q H w Rb nA) (hA : ∀ e i, b ≠ BatchW.portA e i)
    (hB : ∀ e i, b ≠ BatchW.portB e i) (hI : ∀ a, b ≠ BatchW.ind a) (x : Reg (Lx + M) q H w) :
    L.bk b ≠ L.W.e x := by
  cases b with
  | portA e i => exact absurd rfl (hA e i)
  | portB e i => exact absurd rfl (hB e i)
  | ind a => exact absurd rfl (hI a)
  | iL _ k' => exact k'.elim0
  | iR _ k' => exact k'.elim0
  | _ => exact L.f_W _ x

/-- The bank avoids the parent register. -/
lemma bk_ne_r (x : PkB M q H w Rb nA) (i : Fin (Rb * w + Rb * w)) : L.bk x ≠ L.r i := by
  rcases L.bk_cases x with ⟨y, hy⟩ | ⟨s, hs⟩
  · rw [hy]; exact (L.r_W i y).symm
  · rw [hs]; exact (L.r_f i s).symm

lemma r_outside : L.W.Outside L.r := fun i _ => L.r_W i _

lemma labX_ne_r (i : Fin Lx) (j : Fin (Rb * w + Rb * w)) : L.W.labX i ≠ L.r j :=
  (L.r_W j _).symm

/-- The wires of the consumption: the parent register is injective, avoids the banks and the
outer label. -/
lemma feedWires : FeedWires L.r (BatchW.bankReg L.bk) L.W.labX where
  hr := L.r_inj
  hro := fun i j h => by
    obtain ⟨x, hx⟩ := bankReg_mem L.bk j
    exact L.bk_ne_r x i (hx.symm.trans h.symm)
  hlr := L.labX_ne_r

lemma indG_injective : Function.Injective L.W.indG := by
  intro a b h
  have := L.W.inj h
  simpa using this

lemma indG_ne_labX (a : Fin M) (i : Fin Lx) : L.W.indG a ≠ L.W.labX i :=
  L.W.ne_of fun h => natAdd_ne_castAdd' a i (Sum.inl_injective h)

lemma pI_ne_labX (p : Fin q × Fin q) (i : Fin Lx) : L.W.pI p ≠ L.W.labX i := L.W.ne_of (by simp)

lemma indG_ne_yW (a : Fin M) (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    L.W.indG a ≠ L.W.yW c d β := L.W.ne_of (by simp)

lemma pI_ne_yW (p : Fin q × Fin q) (c : Fin H) (d : Fin 3) (β : Fin (w + w)) :
    L.W.pI p ≠ L.W.yW c d β := L.W.ne_of (by simp)

/-- A condition not reading the scratch, the group indicators and the supply's own registers
does not read the bank. -/
lemma indep_bk {α : Sort*} {θ : Bits ι → α} (hf : Indep (fun v => ∃ s, L.f s = v) θ)
    (hg : Indep (fun v => ∃ a, L.W.indG a = v) θ) (hown : Indep L.W.Own θ) :
    Indep (fun v => ∃ x, L.bk x = v) θ := by
  refine (indep_or hown (indep_or hg hf)).mono ?_
  rintro v ⟨x, rfl⟩
  exact L.bk_mem x

/-- **The condition of an indicator-loaded correction** (Section 6.2): with its indicators `e`
and load wire `t` off the bank's scratch and the supply's registers, the condition `GoodInd` does
not read the bank's scratch, the group indicators or the supply's own registers. -/
lemma indep_goodInd {e : Bits (Fin Lx) → ι} {t : ι} (hef : ∀ a s, e a ≠ L.f s)
    (heW : ∀ a x, e a ≠ L.W.e x) (htf : ∀ s, t ≠ L.f s) (htW : ∀ x, t ≠ L.W.e x) :
    Indep (fun v => ∃ s, L.f s = v) (GoodInd L.W.labX e t) ∧
      Indep (fun v => ∃ a, L.W.indG a = v) (GoodInd L.W.labX e t) ∧
      Indep L.W.Own (GoodInd L.W.labX e t) := by
  have key : ∀ U : ι → Prop, (∀ i, ¬U (L.W.labX i)) → (∀ a, ¬U (e a)) → ¬U t →
      Indep U (GoodInd L.W.labX e t) := by
    intro U hl he ht z z' hzz
    have h1 : z ∘ L.W.labX = z' ∘ L.W.labX := funext fun i => hzz _ (hl i)
    have h2 : ∀ a, z (e a) = z' (e a) := fun a => hzz _ (he a)
    have h3 : z t = z' t := hzz _ ht
    simp only [GoodInd, h1, h2, h3]
  refine ⟨key _ (fun i ⟨s, hs⟩ => L.f_W s _ hs) (fun a ⟨s, hs⟩ => hef a s hs.symm)
      (fun ⟨s, hs⟩ => htf s hs.symm),
    key _ (fun i ⟨a, ha⟩ => L.indG_ne_labX a i ha) (fun a ⟨b, hb⟩ => heW a _ hb.symm)
      (fun ⟨b, hb⟩ => htW _ hb.symm),
    key _ (fun i ⟨a, ha⟩ => ?_) (fun a ⟨b, hb⟩ => heW a _ hb.symm)
      (fun ⟨b, hb⟩ => htW _ hb.symm)⟩
  exact L.W.ne_of (by simp) ha

/-! ### The decoders -/

/-- **The decoders** of the binary group register into the group indicators and of the binary
entry register into the entry indicators. -/
def dec (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q) : List (Gate ι) :=
  Circ.decoder g L.gB (L.W.indG ∘ encG) ++ Circ.decoder k L.eB (L.W.pI ∘ enc)

variable (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)

lemma dec_classical : ∀ x ∈ L.dec encG enc, Circ.Classical x := by
  intro x hx
  simp only [dec, List.mem_append] at hx
  rcases hx with hx | hx <;> exact Circ.decoder_classical _ _ _ x hx

/-- The decoders change only the group and entry indicators. -/
lemma dec_not (z : Bits ι) (v : ι) (h1 : ∀ a, L.W.indG a ≠ v) (h2 : ∀ p, L.W.pI p ≠ v) :
    Circ.listFn (L.dec encG enc) z v = z v := by
  simp only [dec, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_of_not (e := L.W.pI ∘ enc) _ _ _ fun s => h2 (enc s),
    listFn_decoder_of_not (e := L.W.indG ∘ encG) _ _ _ fun t => h1 (encG t)]

lemma dec_rev_not (z : Bits ι) (v : ι) (h1 : ∀ a, L.W.indG a ≠ v) (h2 : ∀ p, L.W.pI p ≠ v) :
    Circ.listFn (L.dec encG enc).reverse z v = z v := by
  simp only [dec, List.reverse_append, Circ.listFn_append, Function.comp_apply]
  rw [listFn_decoder_rev_of_not (e := L.W.indG ∘ encG) _ _ _ fun t => h1 (encG t),
    listFn_decoder_rev_of_not (e := L.W.pI ∘ enc) _ _ _ fun s => h2 (enc s)]

/-- The wires of the decoders: the two binary registers and the two families of indicators. -/
lemma dec_frame : Circ.Frame (L.dec encG enc)
    (fun v => (∃ j, L.gB j = v) ∨ (∃ j, L.eB j = v) ∨ (∃ a, L.W.indG a = v) ∨
      ∃ p, L.W.pI p = v) := by
  refine Circ.Frame.append ((Circ.decoder_frame _ _ _).mono ?_)
    ((Circ.decoder_frame _ _ _).mono ?_)
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨encG a, rfl⟩))
  · rintro v (⟨i, rfl⟩ | ⟨a, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨enc a, rfl⟩))

lemma dec_rev_frame : Circ.Frame (L.dec encG enc).reverse
    (fun v => (∃ j, L.gB j = v) ∨ (∃ j, L.eB j = v) ∨ (∃ a, L.W.indG a = v) ∨
      ∃ p, L.W.pI p = v) :=
  fun x hx => L.dec_frame encG enc x (List.mem_reverse.1 hx)

/-- **The action of the decoders** on inputs with clean indicators: one-hot group indicators at
the encoded group and one-hot entry indicators at the encoded entry. -/
lemma dec_effect (z : Bits ι) (hp : ∀ p, z (L.W.pI p) = false)
    (hg : ∀ a, z (L.W.indG a) = false) :
    (∀ a, Circ.listFn (L.dec encG enc) z (L.W.indG a) = decide (a = encG (z ∘ L.gB))) ∧
      ∀ p, Circ.listFn (L.dec encG enc) z (L.W.pI p) = decide (p = enc (z ∘ L.eB)) := by
  simp only [dec, Circ.listFn_append, Function.comp_apply]
  obtain ⟨g1, g2⟩ := decoder_onehot_gen encG L.gB L.W.indG L.indG_injective
    (fun i t => L.gB_W i _) z hg
  set z1 := Circ.listFn (Circ.decoder g L.gB (L.W.indG ∘ encG)) z
  have hz1p : ∀ p, z1 (L.W.pI p) = false := fun p => by
    rw [g2 (L.W.pI p) fun t => L.W.ne_of (by simp)]
    exact hp p
  have hz1eB : z1 ∘ L.eB = z ∘ L.eB :=
    funext fun j => g2 _ fun t h => L.eB_W j _ h.symm
  obtain ⟨e1, e2⟩ := decoder_onehot_gen enc L.eB L.W.pI L.W.pI_inj (fun i p => L.eB_W i _) z1 hz1p
  refine ⟨fun a => ?_, fun p => ?_⟩
  · rw [e2 (L.W.indG a) fun p => L.W.ne_of (by simp), g1 a]
  · rw [e1 p, hz1eB]

/-! ### The call label -/

/-- **The call label**: the outer label, then the binary group register, then the binary entry
register. -/
def cLab : Fin (Lx + g + k) → ι := Fin.append (Fin.append L.W.labX L.gB) L.eB

lemma comp_cLab (z : Bits ι) :
    z ∘ L.cLab = Fin.append (Fin.append (z ∘ L.W.labX) (z ∘ L.gB)) (z ∘ L.eB) := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j => simp [cLab, Fin.append_left]
    | right j => simp [cLab, Fin.append_left, Fin.append_right]
  | right j => simp [cLab, Fin.append_right]

/-- The call label avoids every supply register other than the outer label. -/
lemma cLab_ne (i : Fin (Lx + g + k)) (x : Reg (Lx + M) q H w)
    (hx : ∀ j, x ≠ .inl (Fin.castAdd M j)) : L.cLab i ≠ L.W.e x := by
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      simp only [cLab, Fin.append_left]
      exact L.W.ne_of (hx j).symm
    | right j =>
      simp only [cLab, Fin.append_left, Fin.append_right]
      exact L.gB_W j x
  | right j =>
    simp only [cLab, Fin.append_right]
    exact L.eB_W j x

end ULay

/-! ### The circuit -/

section Circuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb g k : ℕ}

/-- **The packed supply** (Eqs. (169), (170) and (176) with Lemma 6.2): the Hadamards on the `3H`
slots and the supply with the packed consumption of the parent, with the correction `corr`. -/
noncomputable def pCoreG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) : Circ ι :=
  (Circ.ofList L.W.hY).seq
    (L.W.circ (packedFeed (oneTile (nEv q H) w hw) m' rt L.bk L.r corr))

/-- **The compact packed supply**: the decoders of the group and entry registers, the packed
supply and the decoders reversed. -/
noncomputable def pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) : Circ ι :=
  (Circ.ofList (L.dec encG enc)).seq
    ((pCoreG rt L hw m' corr).seq (Circ.ofList (L.dec encG enc).reverse))

end Circuit

/-! ### The records -/

section Records

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb g k : ℕ}

/-- **The packed supply on decoded rows** (Proposition 6.3 with Lemma 6.2). On rows with clean
routing work and stored registers, one-hot group indicators at `a` and entry indicators at `s`, a
clean parent register, the correction condition `P`, clean bank scratch, and `G x a s c` equal to
the matrix `gsl c` read at the label wires `b c` of triple `c`, the Hadamards on the `3H` slots and
the supply with the packed consumption take the parent's pending state to the product, along any
order `l` of the slots, of the compact pending states, with the records `teleWeights (R w)`. -/
theorem records_pCoreG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (hrt : BatchW.Tests m' rt)
    {corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr L.W.labX (BatchW.bankReg L.bk) (packedQ hw G m') P)
    (hPf : Indep (fun v => ∃ s, L.f s = v) P) (hPg : Indep (fun v => ∃ a, L.W.indG a = v) P)
    (hPown : Indep L.W.Own P)
    {A : ℕ} (gsl : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hbY : ∀ c i c' d β, b c i ≠ L.W.yW c' d β)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      L.W.Clean z ∧ z ∘ L.r = bzero ∧ P z ∧ (∀ s, z (L.f s) = false) ∧
        ∃ (a : Fin M) (s : Fin q × Fin q),
          (∀ i, z (L.W.indG i) = decide (i = a)) ∧ (∀ p, z (L.W.pI p) = decide (p = s)) ∧
          ∀ c, G (z ∘ L.W.labX) a s c = gsl c (z ∘ b c)) :
    RecordsAre (pCoreG rt L hw m' corr)
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r) * E)
      ((l.map fun cd => L.W.pendC (gsl cd.1) (b cd.1) cd).prod * E)
      1 (teleWeights (Rb * w)) := by
  refine L.W.records_packed_slots (evE q H) G (oneTile (nEv q H) w hw) m' hm rt hrt hw
    L.bk_injective L.bk_portA L.bk_portB L.bk_ind L.bk_scr L.bk_ne_r L.r_outside
    L.feedWires hc (L.indep_bk hPf hPg hPown) hPown gsl b hbY hl fun z k' hz => ?_
  obtain ⟨hCl, hr0, hP0, hs0, a, s, ha, hs, hG⟩ := hE z k' hz
  refine ⟨⟨⟨hCl, s, hs⟩, hr0, hP0, ⟨fun t i => ?_, fun t i => ?_, fun t k' => k'.elim0,
    fun t k' => k'.elim0, fun j i => ?_, fun j i => ?_, fun n => ?_⟩, a, fun a' => ha a'⟩,
    a, s, ha, hs, hG⟩ <;> exact hs0 _

/-- **The compact packed supply for `H` triples on an abstract layout** (Proposition 6.3 with
Lemma 6.2). Let `G x a s c` be the matrix of triple `c` in group `a` and entry `s` at the outer
label `x`, and let triple `c` read its matrix `gsl c` from the label wires `b c`, which avoid the
slots and the indicators, consistently with `G` at the decoded group and entry on the supported
rows. Let `corr` be a valid correction of the parent's dense bank matrix under a condition `P` that
does not read the bank's scratch, the group indicators or the supply's own registers. On inputs
with clean routing work and stored registers, clean entry and group indicators, a clean parent
register, `P` and clean bank scratch, the decoders, the packed supply and the reversed decoders
take the parent's pending state to the product, along any order `l` of the `3H` slots, of the
compact pending states of the triples, with the records `teleWeights (R w)` of the single packed
consumption. -/
theorem records_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (hrt : BatchW.Tests m' rt)
    {corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr L.W.labX (BatchW.bankReg L.bk) (packedQ hw G m') P)
    (hPf : Indep (fun v => ∃ s, L.f s = v) P) (hPg : Indep (fun v => ∃ a, L.W.indG a = v) P)
    (hPown : Indep L.W.Own P)
    {A : ℕ} (gsl : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hbY : ∀ c i c' d β, b c i ≠ L.W.yW c' d β) (hbG : ∀ c i a, b c i ≠ L.W.indG a)
    (hbP : ∀ c i p, b c i ≠ L.W.pI p)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      L.W.Clean z ∧ (∀ p, z (L.W.pI p) = false) ∧ (∀ a, z (L.W.indG a) = false) ∧
        z ∘ L.r = bzero ∧ P z ∧ ∀ s, z (L.f s) = false)
    (hG : ∀ z k', E z k' ≠ 0 → ∀ c,
      G (z ∘ L.W.labX) (encG (z ∘ L.gB)) (enc (z ∘ L.eB)) c = gsl c (z ∘ b c)) :
    RecordsAre (pSupG rt L hw encG enc m' corr)
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r) * E)
      ((l.map fun cd => L.W.pendC (gsl cd.1) (b cd.1) cd).prod * E)
      1 (teleWeights (Rb * w)) := by
  have hcl := L.dec_classical encG enc
  -- the packed supply on decoded inputs
  have hcore := fun (E' : Matrix (Bits ι) Kc ℂ) hE' =>
    records_pCoreG rt L hw G m' hm hrt hc hPf hPg hPown gsl b hbY hl (E := E') hE'
  -- the decoders commute with the parent's pending state
  have hPin : Circ.listOp (L.dec encG enc) *
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r)) =
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r)) *
        Circ.listOp (L.dec encG enc) := by
    have h1 : selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (L.dec encG enc) =
        Circ.listOp (L.dec encG enc) * selQ L.W.labX L.r (packedQ hw G m') := by
      unfold selQ
      apply comm_mono_id_classical hcl
      intro z
      have e1 : Circ.listFn (L.dec encG enc) z ∘ L.W.labX = z ∘ L.W.labX :=
        funext fun i => L.dec_not encG enc z _ (fun a => L.indG_ne_labX a i)
          (fun p => L.pI_ne_labX p i)
      have e2 : Circ.listFn (L.dec encG enc) z ∘ L.r = z ∘ L.r :=
        funext fun j => L.dec_not encG enc z _ (fun a h => L.r_W j _ h.symm)
          (fun p h => L.r_W j _ h.symm)
      simp only [e1, e2]
    have h2 : Circ.listOp (Circ.hReg L.r) * Circ.listOp (L.dec encG enc) =
        Circ.listOp (L.dec encG enc) * Circ.listOp (Circ.hReg L.r) :=
      listOp_comm_of_disjoint (frame_hReg _) (L.dec_frame encG enc) fun v ⟨j, hj⟩ h => by
        subst hj
        rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
        · exact L.gB_r i j hi
        · exact L.eB_r i j hi
        · exact L.r_W j _ ha.symm
        · exact L.r_W j _ hp.symm
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
  -- the reversed decoders commute with the compact pending states
  have hOut : Circ.listOp (L.dec encG enc).reverse *
      (l.map fun cd => L.W.pendC (gsl cd.1) (b cd.1) cd).prod =
      (l.map fun cd => L.W.pendC (gsl cd.1) (b cd.1) cd).prod *
        Circ.listOp (L.dec encG enc).reverse := by
    have hC : ∀ cd : Fin H × Fin 3, Commute (Circ.listOp (L.dec encG enc).reverse)
        (L.W.pendC (gsl cd.1) (b cd.1) cd) := by
      intro cd
      unfold Wires.pendC
      refine Commute.mul_right ?_ ?_
      · unfold selQ
        refine (comm_mono_id_classical (Circ.classical_reverse hcl) fun z => ?_).symm
        have e1 : Circ.listFn (L.dec encG enc).reverse z ∘ b cd.1 = z ∘ b cd.1 :=
          funext fun i => L.dec_rev_not encG enc z _ (fun a h => hbG cd.1 i a h.symm)
            (fun p h => hbP cd.1 i p h.symm)
        have e2 : Circ.listFn (L.dec encG enc).reverse z ∘ L.W.yW cd.1 cd.2 =
            z ∘ L.W.yW cd.1 cd.2 :=
          funext fun β => L.dec_rev_not encG enc z _ (fun a => L.indG_ne_yW a _ _ β)
            (fun p => L.pI_ne_yW p _ _ β)
        simp only [e1, e2]
      · exact listOp_comm_of_disjoint (L.dec_rev_frame encG enc) (frame_hReg _)
          fun v h ⟨β, hβ⟩ => by
            subst hβ
            rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨p, hp⟩
            · exact L.gB_W i _ hi
            · exact L.eB_W i _ hi
            · exact L.indG_ne_yW a _ _ β ha
            · exact L.pI_ne_yW p _ _ β hp
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
    obtain ⟨cd, -, rfl⟩ := List.mem_map.1 hy
    exact hC cd
  refine records_around hcl (pCoreG rt L hw m' corr) hPin hOut ?_ hcore
    (fun z k' hz => And.intro (hE z k' hz) (hG z k' hz))
  -- the decoded rows
  rintro z ⟨⟨hCl, hp0, hg0, hr0, hP0, hs0⟩, hG0⟩
  obtain ⟨d1, d2⟩ := L.dec_effect encG enc z hp0 hg0
  have hnot : ∀ v, (∀ a, L.W.indG a ≠ v) → (∀ p, L.W.pI p ≠ v) →
      Circ.listFn (L.dec encG enc) z v = z v := fun v h1 h2 => L.dec_not encG enc z v h1 h2
  have hW : ∀ y, Circ.listFn (L.dec encG enc) z (L.W.e (.inr (.inr y))) =
      z (L.W.e (.inr (.inr y))) := fun y =>
    hnot _ (fun a => L.W.ne_of (by simp)) (fun p => L.W.ne_of (by simp))
  have hlabX : Circ.listFn (L.dec encG enc) z ∘ L.W.labX = z ∘ L.W.labX :=
    funext fun i => hnot _ (fun a => L.indG_ne_labX a i) (fun p => L.pI_ne_labX p i)
  have hb : ∀ c, Circ.listFn (L.dec encG enc) z ∘ b c = z ∘ b c := fun c =>
    funext fun i => hnot _ (fun a h => hbG c i a h.symm) (fun p h => hbP c i p h.symm)
  have hPz : P (Circ.listFn (L.dec encG enc) z) := by
    have h := indep_or hPg hPown z (Circ.listFn (L.dec encG enc) z) fun v hv =>
      (hnot v (fun a h => hv (Or.inl ⟨a, h⟩ : (∃ a, L.W.indG a = v) ∨ L.W.Own v))
        (fun p h => hv (Or.inr ⟨_, h⟩ : (∃ a, L.W.indG a = v) ∨ L.W.Own v))).symm
    rw [← h]
    exact hP0
  refine ⟨?_, ?_, hPz, fun s => ?_, encG (z ∘ L.gB), enc (z ∘ L.eB), d1, d2, fun c => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hCl
    exact ⟨fun a => (hW _).trans (c1 a), fun b => (hW _).trans (c2 b),
      fun p => (hW _).trans (c3 p), fun p => (hW _).trans (c4 p),
      fun c k' β => (hW _).trans (c5 c k' β)⟩
  · funext j
    rw [Function.comp_apply, hnot _ (fun a h => L.r_W j _ h.symm) (fun p h => L.r_W j _ h.symm)]
    exact congrFun hr0 j
  · rw [hnot _ (fun a h => L.f_W _ _ h.symm) (fun p h => L.f_W _ _ h.symm)]
    exact hs0 s
  · rw [hlabX, hb c]
    exact hG0 c

/-- **The compact packed supply with the call label** (Proposition 6.3 with Lemma 6.2): the same as
`records_pSupG` when every triple reads its matrix from the call label made of the outer label,
the group register and the entry register, and the matrix of triple `c` in group `a` and entry `s`
at the outer label `x` is `gsl c` at the label `(x, encG⁻¹ a, enc⁻¹ s)`. -/
theorem records_pSupG_lab (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (hrt : BatchW.Tests m' rt)
    {corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr L.W.labX (BatchW.bankReg L.bk) (packedQ hw G m') P)
    (hPf : Indep (fun v => ∃ s, L.f s = v) P) (hPg : Indep (fun v => ∃ a, L.W.indG a = v) P)
    (hPown : Indep L.W.Own P)
    (gsl : Fin H → Bits (Fin (Lx + g + k)) → Matrix (Fin w) (Fin w) (ZMod 2))
    (hG : ∀ x a s c, G x a s c = gsl c (Fin.append (Fin.append x (encG.symm a)) (enc.symm s)))
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      L.W.Clean z ∧ (∀ p, z (L.W.pI p) = false) ∧ (∀ a, z (L.W.indG a) = false) ∧
        z ∘ L.r = bzero ∧ P z ∧ ∀ s, z (L.f s) = false) :
    RecordsAre (pSupG rt L hw encG enc m' corr)
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r) * E)
      ((l.map fun cd => L.W.pendC (gsl cd.1) L.cLab cd).prod * E)
      1 (teleWeights (Rb * w)) :=
  records_pSupG rt L hw encG enc G m' hm hrt hc hPf hPg hPown gsl (fun _ => L.cLab)
    (fun _ i _ _ _ => L.cLab_ne i _ fun j => by simp)
    (fun _ i a => L.cLab_ne i _ fun j h => natAdd_ne_castAdd' a j (Sum.inl_injective h))
    (fun _ i p => L.cLab_ne i _ fun j => by simp) hl hE
    (fun z _ _ c => by
      rw [hG, L.comp_cLab, Equiv.symm_apply_apply, Equiv.symm_apply_apply])

end Records

end USup

end Level

end Graded
