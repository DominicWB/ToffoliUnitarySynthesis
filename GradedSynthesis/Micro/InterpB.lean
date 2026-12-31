import GradedSynthesis.Micro.LeafCode

/-!
# The leaf interpreter for the code with remainder bits

The decoder of `Micro/Dec.lean` scans pure unary blocks (`B = 0`). Here the same scan
(`SLP.lookB`, with no scale bits) reads blocks with `B` remainder bits (`decPB`). Its number of
gates does not depend on `B` (`SLP.length_lookB`), so the program is transported once to the
gate count `nD` of the unary decoder (`length_decGatesB`), and the interpreter wires `IWm`, the
scratch `ScrM`, the decoder wires `φD` and the data and flag operations are reused unchanged.

* `decPB_eval`: the decoder outputs encode the lookup state `decLB B p a` of the scan;
* the interpreter is written once for any decoder program `P` whose outputs encode a lookup
  function `Lk` (`decCP`, `midLP`, `ipLP`): on a clean scratch it acts as
  `csemG Lk p = H · Σ_a |a⟩⟨a| ⊗ MsL (Lk p a) · H` (`listOp_ipLP_Emb`), and for **every** input
  it preserves the program register and the scratch (`listOp_ipLP_apply`);
* `listOp_ipLB_Emb`, `YmB_clean`: for the decoder with seven remainder bits the interpreter acts
  as the leaf operator `Micro.csemLB 7` of every string, well formed or not.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

/-- A Boolean program with its gate count transported along an equality. -/
def BProg.castN {I O : Type*} {n n' : ℕ} (h : n = n') (P : BProg I n O) : BProg I n' O :=
  h ▸ P

lemma BProg.eval_castN {I O : Type*} {n n' : ℕ} (h : n = n') (P : BProg I n O) (x : Bits I) :
    (P.castN h).eval x = P.eval x := by
  subst h
  rfl

namespace Micro

open SLP

/-! ### The decoder with remainder bits -/

section DecB

variable (B bexp m K : ℕ)

/-- The scan of the program bits for the address with `B` remainder bits per block. -/
def decLookB : List G × SS :=
  lookB B (Prog.k2 bexp) m 0 K (K + m) (K + m + 1) (fun _ => 0) (fun i => i) (fun j => K + j)
    (K + m + 2)

/-- The decoder's gates. -/
def decGatesB : List G := [gConst false, gConst true] ++ (decLookB B bexp m K).1

/-- Output signal indices. -/
def decOutIdxB : DecO bexp → ℕ
  | .inl _ => (decLookB B bexp m K).2.fd
  | .inr (.inl i) => (decLookB B bexp m K).2.ob i
  | .inr (.inr _) => (decLookB B bexp m K).2.os

/-- **The gate count does not depend on the remainder width.** -/
lemma length_decGatesB : (decGatesB B bexp m K).length = nD bexp m K := by
  rw [nD, length_decGates]
  simp only [decGatesB, List.length_append, List.length_cons, List.length_nil, decLookB,
    length_lookB]

/-- The specification of the decoder's signals for arbitrary inputs. -/
lemma decB_spec (e : ℕ → Bool) :
    SSLt B (Prog.k2 bexp) m (decLookB B bexp m K).2 (K + m + 2 + lookLen (Prog.k2 bexp) m 0 K) ∧
    Enc B (Prog.k2 bexp) m (val (K + m) (decGatesB B bexp m K) e) (decLookB B bexp m K).2
      (frun B (2 ^ Prog.k2 bexp)
        ⟨0, 0, false, .rem (bv m fun i => val (K + m) (decGatesB B bexp m K) e (K + i))⟩
        (bodyBits (val (K + m) (decGatesB B bexp m K) e) (fun i => i) K)) := by
  set V := val (K + m) (decGatesB B bexp m K) e with hVdef
  have hc := consC_val (K + m) (decGatesB B bexp m K) e
  rw [← hVdef, decGatesB, consC_append] at hc
  obtain ⟨h01, hl⟩ := hc
  have hV0 : V (K + m) = false := by
    have := h01 0 (by simp)
    simpa [evq_gConst] using this
  have hV1 : V (K + m + 1) = true := by
    have := h01 1 (by simp)
    simpa [evq_gConst] using this
  simp only [List.length_cons, List.length_nil] at hl
  have h := lookB_spec (B := B) (k2 := Prog.k2 bexp) (w := m) (ns := 0) (Kb := K) (f0 := K + m)
    (t1 := K + m + 1) (sx := fun _ => 0) (xs := fun i => i) (u := fun j => K + j)
    (n := K + m + 2) (V := V) (fun j hj => absurd hj (Nat.not_lt_zero j))
    (fun i hi => by omega) (fun i hi => by omega) (by omega) (by omega) hV0 hV1 hl
  simpa [bv, Nat.shiftRight_zero, decLookB] using h

lemma decOutIdxB_lt (o : DecO bexp) :
    decOutIdxB B bexp m K o < (K + m) + (decGatesB B bexp m K).length := by
  obtain ⟨h, -⟩ := decB_spec B bexp m K (fun _ => false)
  rw [length_decGatesB, nD, length_decGates]
  obtain ⟨-, -, -, -, hfd, hob, hos⟩ := h
  rcases o with u | i | u
  · show (decLookB B bexp m K).2.fd < _
    omega
  · show (decLookB B bexp m K).2.ob i < _
    have := hob i i.isLt
    omega
  · show (decLookB B bexp m K).2.os < _
    omega

/-- **The decoder program with `B` remainder bits**, with the gate count of the unary decoder. -/
def decPB : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp) :=
  (toBProg (K + m) (decGatesB B bexp m K) (decOutIdxB B bexp m K)
    (decOutIdxB_lt B bexp m K)).castN (length_decGatesB B bexp m K)

/-- **The decoder computes the encoded lookup state of the scan with `B` remainder bits.** -/
theorem decPB_eval (p : Bits (Fin K)) (a : Bits (Fin m)) :
    (decPB B bexp m K).eval (decIn m K p a) = decOut bexp (decLB B bexp m K p a) := by
  funext o
  rw [decPB, BProg.eval_castN, toBProg_eval]
  set e := extX (decIn m K p a) with he
  obtain ⟨-, hEnc⟩ := decB_spec B bexp m K e
  set V := val (K + m) (decGatesB B bexp m K) e with hV
  have hVe : ∀ i < K + m, V i = e i := fun i hi => val_of_lt _ _ hi
  have haddr : (bv m fun i => V (K + i)) = Prog.aval a := by
    unfold Prog.aval
    apply bv_congr
    intro i hi
    rw [hVe _ (by omega), he, extX_decIn_add p a hi, dif_pos hi]
  have hbody : bodyBits V (fun i => i) K = pbits K p := by
    unfold bodyBits pbits
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    show V i = _
    rw [hVe _ (by omega), he, extX_decIn_lt p a hi, dif_pos hi]
  rw [haddr, hbody] at hEnc
  obtain ⟨-, -, -, -, -, hL⟩ := hEnc
  unfold decLB
  generalize (frun B (2 ^ Prog.k2 bexp) ⟨0, 0, false, .rem (Prog.aval a)⟩ (pbits K p)).L = L
    at hL ⊢
  cases L with
  | found oP oS =>
    obtain ⟨hfd, -, hob, hos⟩ := hL
    rcases o with u | i | u
    · exact hfd
    · exact hob i i.isLt
    · exact hos
  | rem r =>
    obtain ⟨hfd, hob, hos, -, -⟩ := hL
    rcases o with u | i | u
    · exact hfd
    · exact hob i i.isLt
    · exact hos

end DecB

/-! ### The interpreter of a decoder program -/

section Gen

variable {bexp m K : ℕ} (P : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp))

/-- The decoder's compiled gates on the interpreter wires. -/
noncomputable def decCP : List (Gate (IWm bexp m K)) := P.compile.map (Gate.map φD)

/-- **The decoder on a clean scratch**: the outputs are XOR-ed with the decoded lookup state. -/
theorem listFn_decCP {Lk : Bits (Fin K) → Bits (Fin m) → LSt}
    (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a)) (p : Bits (Fin K))
    (q : Bits (QL bexp m)) (y : Bits (DecO bexp)) :
    Circ.listFn (decCP P) (asm p q (scrY y)) =
      asm p q (scrY fun o => xor (y o) (decOut bexp (Lk p (adr q)) o)) := by
  unfold decCP
  rw [listFn_mapG φD_injective, comp_φD]
  have h0 : (scrY y : Bits (ScrM bexp m K)) ∘ Sum.inl = fun _ => false := rfl
  have h1 : (scrY y : Bits (ScrM bexp m K)) ∘ Sum.inr ∘ Sum.inl = y := rfl
  rw [h0, h1, BProg.listFn_compile, hP]
  funext w
  rcases w with j | qq | (d | o | f)
  · rw [show (Sum.inl j : IWm bexp m K) = φD (.inl (Fin.castAdd m j)) by simp [φD, progW],
      φD_injective.extend_apply]
    simp [BProg.st, decIn, asm, φD, progW]
  · rcases qq with (i | u) | b
    · rw [show (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))) : IWm bexp m K) =
          φD (.inl (Fin.natAdd K i)) by simp [φD, addrW, qW], φD_injective.extend_apply]
      simp [BProg.st, decIn, asm, adr, φD, addrW, qW]
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨u', hu'⟩
        rcases u' with i' | j' | o'
        · revert hu'
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
        · simp [φD, dAncW] at hu'
        · simp [φD, dOutW] at hu')]
      rfl
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨u', hu'⟩
        rcases u' with i' | j' | o'
        · revert hu'
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
        · simp [φD, dAncW] at hu'
        · simp [φD, dOutW] at hu')]
      rfl
  · rw [show (Sum.inr (Sum.inr (Sum.inl d)) : IWm bexp m K) = φD (.inr (.inl d)) from rfl,
      φD_injective.extend_apply]
    rfl
  · rw [show (Sum.inr (Sum.inr (Sum.inr (Sum.inl o))) : IWm bexp m K) = φD (.inr (.inr o))
      from rfl, φD_injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨u', hu'⟩
      rcases u' with i' | j' | o'
      · revert hu'
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i' <;> simp [φD, progW, addrW, qW]
      · simp [φD, dAncW] at hu'
      · simp [φD, dOutW] at hu')]
    rfl

lemma classical_decCP : ∀ g ∈ decCP P, Circ.Classical g := by
  intro g hg
  simp only [decCP, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have := BProg.classical_compile _ g₀ hg₀
  cases g₀ <;> trivial

/-- **The middle block**: decode, the data operation, erase the decoded tuple. -/
noncomputable def midLP : List (Gate (IWm bexp m K)) :=
  decCP P ++ dataOp bexp m K ++ decCP P

lemma noH_midLP : Circ.NoH (midLP P) := by
  intro g hg
  simp only [midLP, List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact (classical_decCP P g h).isH
  · exact noH_dataOp g h
  · exact (classical_decCP P g h).isH

variable {P} {Lk : Bits (Fin K) → Bits (Fin m) → LSt}
  (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a))
include hP

/-- **The middle block on a clean scratch.** -/
theorem listFn_midLP (p : Bits (Fin K)) (q : Bits (QL bexp m)) :
    Circ.listFn (midLP P) (asm p q (scrY fun _ => false)) =
      asm p (stepQ (decOut bexp (Lk p (adr q))) q) (scrY fun _ => false) := by
  unfold midLP
  simp only [Circ.listFn_append, Function.comp_apply]
  rw [listFn_decCP P hP]
  have e1 : (fun o => xor false (decOut bexp (Lk p (adr q)) o)) = decOut bexp (Lk p (adr q)) := by
    funext o; simp
  rw [e1, listFn_dataOp, listFn_decCP P hP, adr_stepQ]
  congr 2
  funext o
  simp

/-- **The phase of the middle block on a clean scratch.** -/
theorem listPh_midLP (p : Bits (Fin K)) (q : Bits (QL bexp m)) :
    Circ.listPh (midLP P) (asm p q (scrY fun _ => false)) = phY (decOut bexp (Lk p (adr q))) := by
  unfold midLP
  rw [Circ.listPh_append, Circ.listPh_append, Circ.listPh_classical _ (classical_decCP P),
    Circ.listPh_classical _ (classical_decCP P), listFn_decCP P hP]
  have e1 : (fun o => xor false (decOut bexp (Lk p (adr q)) o)) = decOut bexp (Lk p (adr q)) := by
    funext o; simp
  rw [e1, listPh_dataOp]
  simp

omit hP in
/-- The entries of the lifted selected branch operators of a lookup function. -/
lemma liftOp_selG_apply (p : Bits (Fin K)) (q'' q : Bits (QL bexp m)) :
    liftOp Prog.eL (selectOp fun a => Prog.MsL (Lk p a)) q'' q =
      if q'' = stepQ (decOut bexp (Lk p (adr q))) q then τL bexp (Lk p (adr q)) else 0 := by
  rw [liftOp_eL_apply]
  unfold selectOp
  simp only [Matrix.of_apply]
  have hadr : (q ∘ Prog.eL) ∘ Sum.inl = adr q := rfl
  by_cases h1 : (q'' ∘ Prog.eL) ∘ Sum.inl = (q ∘ Prog.eL) ∘ Sum.inl
  · rw [if_pos h1, MsL_eq, mono_apply, h1, hadr]
    have key : ((q'' ∘ Prog.eL) ∘ Sum.inr = σL (Lk p (adr q)) ((q ∘ Prog.eL) ∘ Sum.inr)) ↔
        q'' = stepQ (decOut bexp (Lk p (adr q))) q := by
      constructor
      · intro h2
        apply eL_comp_inj
        rw [stepQ_eL]
        funext v
        rcases v with i | w
        · exact congrFun h1 i
        · exact congrFun h2 w
      · rintro rfl
        rw [stepQ_eL]
        rfl
    by_cases h2 : (q'' ∘ Prog.eL) ∘ Sum.inr = σL (Lk p (adr q)) ((q ∘ Prog.eL) ∘ Sum.inr)
    · rw [if_pos h2, if_pos (key.1 h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (key.2 h))]
  · rw [if_neg h1, if_neg]
    rintro rfl
    apply h1
    rw [stepQ_eL]
    rfl

/-- **The middle block on a clean scratch is the selected branch operators.** -/
theorem listOp_midLP_Emb (p : Bits (Fin K)) :
    Circ.listOp (midLP P) * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * liftOp Prog.eL (selectOp fun a => Prog.MsL (Lk p a)) := by
  rw [Circ.listOp_eq_mono _ (noH_midLP P)]
  ext z q
  rw [Emb, mul_bemb_apply, mono_apply, listFn_midLP hP, listPh_midLP hP, bemb_mul_apply]
  by_cases hz : z = asm p (stepQ (decOut bexp (Lk p (adr q))) q) (scrY fun _ => false)
  · rw [if_pos hz, Finset.sum_eq_single (stepQ (decOut bexp (Lk p (adr q))) q)]
    · rw [if_pos hz, liftOp_selG_apply, if_pos rfl, phY_decOut]
    · intro q'' _ hq''
      rw [if_neg]
      intro h
      exact hq'' (asm_injective p _ (h.symm.trans hz))
    · simp
  · rw [if_neg hz]
    symm
    apply Finset.sum_eq_zero
    intro q'' _
    split_ifs with h
    · rw [liftOp_selG_apply, if_neg]
      rintro rfl
      exact hz h
    · rfl

omit hP in
variable (P) in
/-- **The interpreter of a decoder program.** -/
noncomputable def ipLP : List (Gate (IWm bexp m K)) :=
  hA bexp m K ++ midLP P ++ hA bexp m K

omit hP in
variable (Lk) in
/-- **The leaf operator of a lookup function**: `H · Σ_a |a⟩⟨a| ⊗ MsL (Lk p a) · H` on
`(address ⊕ flag) ⊕ data`. -/
noncomputable def csemG (p : Bits (Fin K)) : Op (QL bexp m) :=
  liftOp Prog.eL (Logical.HcG m (Unit ⊕ Fin bexp) * (selectOp fun a => Prog.MsL (Lk p a)) *
    Logical.HcG m (Unit ⊕ Fin bexp))

/-- **The interpreter on a clean scratch is the leaf operator of its program.** -/
theorem listOp_ipLP_Emb (p : Bits (Fin K)) :
    Circ.listOp (ipLP P) * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * csemG Lk p := by
  unfold ipLP csemG
  rw [Circ.listOp_append, Circ.listOp_append, listOp_hA, liftOp_mul Prog.eL.injective,
    liftOp_mul Prog.eL.injective]
  simp only [Matrix.mul_assoc]
  rw [liftOp_qW_Emb, ← Matrix.mul_assoc (Circ.listOp (midLP P)), listOp_midLP_Emb hP,
    Matrix.mul_assoc, ← Matrix.mul_assoc (liftOp qW _), liftOp_qW_Emb]
  simp only [Matrix.mul_assoc]

omit hP

variable (P)

/-! #### Preservation of the program register and the scratch -/

/-- **The middle block preserves every wire but the flag and the data**, for every input. -/
theorem listFn_midLP_other (z : Bits (IWm bexp m K)) (v : IWm bexp m K) (hv : ¬ DataW v) :
    Circ.listFn (midLP P) z v = z v := by
  unfold midLP
  simp only [Circ.listFn_append, Function.comp_apply]
  set z1 := Circ.listFn (decCP P) z with hz1
  set z2 := Circ.listFn (dataOp bexp m K) z1 with hz2
  have hD : ∀ (y : Bits (IWm bexp m K)) (u : BW (Fin (K + m)) (nD bexp m K) (DecO bexp)),
      Circ.listFn (decCP P) y (φD u) = Circ.listFn P.compile (y ∘ φD) u := by
    intro y u
    unfold decCP
    rw [listFn_mapG φD_injective, φD_injective.extend_apply]
  have hN : ∀ (y : Bits (IWm bexp m K)) (w : IWm bexp m K), (¬ ∃ u, φD u = w) →
      Circ.listFn (decCP P) y w = y w := by
    intro y w hw
    unfold decCP
    rw [listFn_mapG φD_injective, Function.extend_apply' _ _ _ hw]
  have h21 : ∀ u, z2 (φD u) = z1 (φD u) := fun u => listFn_dataOp_other z1 _ (not_dataW_φD u)
  have h1z : ∀ u, BProg.NotOut u → z1 (φD u) = z (φD u) := by
    intro u hu
    rw [hz1, hD, BProg.listFn_compile_notOut _ _ _ hu]
    rfl
  by_cases hr : ∃ u, φD u = v
  · obtain ⟨u, rfl⟩ := hr
    rw [hD]
    rcases u with i | j | o
    · rw [BProg.listFn_compile_notOut _ _ _ (fun o h => by cases h)]
      show z2 (φD _) = _
      rw [h21, h1z _ (fun o h => by cases h)]
    · rw [BProg.listFn_compile_notOut _ _ _ (fun o h => by cases h)]
      show z2 (φD _) = _
      rw [h21, h1z _ (fun o h => by cases h)]
    · rw [BProg.listFn_compile_out]
      have hc : Circ.listFn P.fwd (z2 ∘ φD) (BProg.sigW (P.out o)) =
          Circ.listFn P.fwd (z ∘ φD) (BProg.sigW (P.out o)) := by
        apply BProg.listFn_fwd_congr
        intro w hw
        show z2 (φD w) = z (φD w)
        rw [h21, h1z w hw]
      rw [hc]
      show xor (z2 (φD (.inr (.inr o)))) _ = _
      rw [h21, hz1, hD, BProg.listFn_compile_out]
      simp only [Function.comp_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [hN _ _ hr, hz2, listFn_dataOp_other z1 v hv, hz1, hN _ _ hr]

lemma keepsE_midLP : KeepsE PS (Circ.listOp (midLP P)) := by
  intro z z' h v hv
  rw [Circ.listOp_eq_mono _ (noH_midLP P), mono_apply] at h
  by_cases hz : z = Circ.listFn (midLP P) z'
  · rw [hz, listFn_midLP_other P z' v (by
      rintro (h' | ⟨b, h'⟩)
      · exact hv _ h'
      · exact hv _ h')]
  · rw [if_neg hz] at h; exact absurd rfl h

lemma keepsE_ipLP : KeepsE PS (Circ.listOp (ipLP P)) := by
  unfold ipLP
  rw [Circ.listOp_append, Circ.listOp_append]
  exact keepsE_hA.mul ((keepsE_midLP P).mul keepsE_hA)

/-- The interpreter restricted to a program value and a scratch value. -/
noncomputable def YmP (p : Bits (Fin K)) (s : Bits (ScrM bexp m K)) : Op (QL bexp m) :=
  Matrix.of fun q q' => Circ.listOp (ipLP P) (asm p q s) (asm p q' s)

/-- **The interpreter is block diagonal** in the program register and the scratch, for every
input. -/
theorem listOp_ipLP_apply (z z' : Bits (IWm bexp m K)) :
    Circ.listOp (ipLP P) z z' =
      if z ∘ Sum.inl = z' ∘ Sum.inl ∧ z ∘ Sum.inr ∘ Sum.inr = z' ∘ Sum.inr ∘ Sum.inr then
        YmP P (z' ∘ Sum.inl) (z' ∘ Sum.inr ∘ Sum.inr) (z ∘ Sum.inr ∘ Sum.inl)
          (z' ∘ Sum.inr ∘ Sum.inl)
      else 0 := by
  split_ifs with h
  · unfold YmP
    rw [Matrix.of_apply]
    conv_lhs => rw [asm_decomp z, asm_decomp z', h.1, h.2]
  · by_contra hne
    apply h
    have hk := keepsE_ipLP P z z' hne
    refine ⟨funext fun j => hk (.inl j) (fun q hq => by cases hq),
      funext fun s => hk (.inr (.inr s)) (fun q hq => by cases hq)⟩

/-- **On a clean scratch the restriction is the leaf operator.** -/
theorem YmP_clean (hP : ∀ p a, P.eval (decIn m K p a) = decOut bexp (Lk p a))
    (p : Bits (Fin K)) : YmP P p (fun _ => false) = csemG Lk p := by
  ext q q'
  have h := congrFun (congrFun (listOp_ipLP_Emb hP p) (asm p q (scrY fun _ => false))) q'
  rw [Emb, mul_bemb_apply, bemb_mul_apply_of_injective (asm_injective p _)] at h
  rw [scrY_zero] at h
  unfold YmP
  rw [Matrix.of_apply, h]

/-- **Length of the interpreter** (`nD = 2 + (13 + 7m + 4 k₂) K`, `nF = 2 bexp`). -/
theorem length_ipLP :
    (ipLP P).length ≤ 2 * m + 16 * nD bexp m K + 8 * nF bexp + 6 * bexp + 12 := by
  have hD := BProg.length_compile_le P
  have hF := BProg.length_compile_le (flagP bexp)
  have hcD : Fintype.card (DecO bexp) = 2 * bexp + 3 := by
    simp [DecO, Prog.k2]; ring
  rw [hcD] at hD
  simp only [Fintype.card_unit] at hF
  have hA' : (hA bexp m K).length = m := by
    simp [hA, Circ.hLayer, Logical.coinW]
  have hcx : ∀ c : Fin bexp → IWm bexp m K, (Circ.cxReg c dataW).length = bexp := by
    intro c; simp [Circ.cxReg]
  have e2 : nF bexp = (flagGates bexp).length := rfl
  unfold ipLP midLP dataOp dataCl decCP flC
  simp only [List.length_append, List.length_map, hA', hcx, List.length_cons, List.length_nil]
  omega

end Gen

/-! ### The interpreter for seven remainder bits -/

section Seven

variable (bexp m K : ℕ)

/-- The decoder with seven remainder bits. -/
abbrev decP7 : BProg (Fin (K + m)) (nD bexp m K) (DecO bexp) := decPB 7 bexp m K

/-- **The interpreter of the leaf code with seven remainder bits.** -/
noncomputable abbrev ipLB : List (Gate (IWm bexp m K)) := ipLP (decP7 bexp m K)

lemma csemG_decLB (p : Bits (Fin K)) : csemG (decLB 7 bexp m K) p = csemLB 7 bexp m K p := rfl

/-- **On a clean scratch the interpreter acts as the leaf operator `Micro.csemLB 7` of its
program**, for every string of `K` bits. -/
theorem listOp_ipLB_Emb (p : Bits (Fin K)) :
    Circ.listOp (ipLB bexp m K) * Emb p (scrY fun _ => false) =
      Emb p (scrY fun _ => false) * csemLB 7 bexp m K p :=
  listOp_ipLP_Emb (decPB_eval 7 bexp m K) p

/-- **The restriction to a clean scratch is `Micro.csemLB 7`.** -/
theorem YmB_clean (p : Bits (Fin K)) :
    YmP (decP7 bexp m K) p (fun _ => false) = csemLB 7 bexp m K p :=
  YmP_clean (decP7 bexp m K) (decPB_eval 7 bexp m K) p

end Seven

end Micro

end Graded
