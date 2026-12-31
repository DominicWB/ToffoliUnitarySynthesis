import GradedSynthesis.Algo.Bounds

/-!
# Simulation of the compiler by an executed program (Section 8)

The compiler of Section 8 (`Algo.search`, `Algo.stage`, `Algo.stages`) is stated on complex
matrices, with classical decisions (`bdec`) and with charges given as functions of the abstract
data. The **executed compiler** performs the same steps on explicit data: every value it uses
is the value of a counted computation (`Exec.Cnt`) and every charge is the count of that
computation. This file states the executed program for **arbitrary explicit operations**
satisfying value lemmas, and proves that it simulates the compiler with the charges equal to the
counts:

* `Rnd.map`, `Rnd.bind_sim`, `Rnd.retry_sim`, `Rnd.piR_map`: the image of a randomised
  program under a function of its outputs, and the simulation of compositions, retries and
  independent products;
* `XSearch`: explicit targets with a representation predicate and a canonical representation,
  and the executed node test returning the decision, the node data and the child targets;
  `searchX` (**the executed basis search**) and `sim_search`: its image under forgetting the
  explicit data is the basis search `search` with the charge `tcO` (the count of the executed
  node test at the canonical representation);
* `XStage`: the executed leaf draw, the executed attempt (description, block and root test) and
  the executed residual; `stageX`, `stagesX` (**the executed stages**) and `sim_stage`,
  `sim_stages`: the executed stages are the stages `stages` with the charges `tcO`, `acO`, `rcO`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

namespace Graded

namespace Algo

namespace Rnd

variable {α β γ δ : Type}

/-! ### Images and simulations -/

/-- **The image of a randomised program** under a function of its output. -/
def map (f : α → β) (r : Rnd α) : Rnd β := bind r fun a => ret (f a)

@[simp] lemma map_ret (f : α → β) (a : α) : map f (ret a) = ret (f a) := rfl

lemma map_bind (f : β → γ) (r : Rnd α) (k : α → Rnd β) :
    map f (bind r k) = bind r fun a => map f (k a) :=
  bind_assoc r k _

lemma map_id' : ∀ r : Rnd α, map (fun a => a) r = r
  | ret _ => rfl
  | coin k => by
    show coin (fun b => map (fun a => a) (k b)) = coin k
    congr 1; funext b; exact map_id' (k b)
  | tick c r => by
    show tick c (map (fun a => a) r) = tick c r
    rw [map_id' r]

/-- **Simulation of a composition**: if `r` simulates `r'` through `f` and every continuation
after a possible output `a` simulates the continuation after `f a` through `g`, the composition
simulates the composition. -/
lemma bind_sim {f : α → β} {g : γ → δ} {k' : β → Rnd δ} :
    ∀ (r : Rnd α) (k : α → Rnd γ), (∀ a, Outs r a → map g (k a) = k' (f a)) →
      map g (bind r k) = bind (map f r) k'
  | ret a, k, hk => hk a rfl
  | coin k₀, k, hk => by
    show coin (fun b => map g (bind (k₀ b) k)) = coin fun b => bind (map f (k₀ b)) k'
    congr 1
    funext b
    exact bind_sim (k₀ b) k fun a ha => hk a (by cases b <;> simp [Outs, ha])
  | tick c r, k, hk => by
    show tick c (map g (bind r k)) = tick c (bind (map f r) k')
    rw [bind_sim r k fun a ha => hk a ha]

lemma bind_sim' {r : Rnd α} {r' : Rnd β} {f : α → β} {g : γ → δ} {k : α → Rnd γ}
    {k' : β → Rnd δ} (hr : map f r = r') (hk : ∀ a, Outs r a → map g (k a) = k' (f a)) :
    map g (bind r k) = bind r' k' := by
  rw [← hr]; exact bind_sim r k hk

lemma outs_map {f : α → β} {r : Rnd α} {b : β} (h : Outs (map f r) b) :
    ∃ a, Outs r a ∧ b = f a := by
  unfold map at h
  rw [outs_bind] at h
  obtain ⟨a, ha, h2⟩ := h
  exact ⟨a, ha, h2⟩

lemma outs_map_of {f : α → β} {r : Rnd α} {a : α} (h : Outs r a) : Outs (map f r) (f a) := by
  unfold map
  rw [outs_bind]
  exact ⟨a, h, rfl⟩

/-- **Simulation of retries.** -/
lemma retry_sim {d : Rnd α} {d' : Rnd β} {f : α → β} {acc : α → Bool} {acc' : β → Bool}
    (hd : map f d = d') (hacc : ∀ a, Outs d a → acc a = acc' (f a)) :
    ∀ m : ℕ, map (Option.map f) (retry d acc m) = retry d' acc' m
  | 0 => rfl
  | m + 1 => by
    show map (Option.map f) (bind d fun b => if acc b then ret (some b) else retry d acc m) =
      bind d' fun b => if acc' b then ret (some b) else retry d' acc' m
    refine bind_sim' hd fun a ha => ?_
    rw [← hacc a ha]
    by_cases h : acc a = true
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; exact retry_sim hd hacc m

/-- **Independent products commute with images.** -/
lemma piFin_map (g : β → γ) : ∀ (n : ℕ) (rs : Fin n → Rnd β),
    map (fun x i => g (x i)) (piFin n rs) = piFin n fun i => map g (rs i)
  | 0, rs => by
    show ret _ = ret _
    congr 1; funext i; exact i.elim0
  | n + 1, rs => by
    simp only [piFin]
    refine bind_sim (rs 0) _ fun b _ => ?_
    refine bind_sim' (piFin_map g n fun i => rs i.succ) fun x _ => ?_
    show ret _ = ret _
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma piR_map {ι : Type} [Fintype ι] [Rk ι] (g : β → γ) (rs : ι → Rnd β) :
    map (fun x i => g (x i)) (piR rs) = piR fun i => map g (rs i) := by
  unfold piR
  exact bind_sim' (piFin_map g _ _) fun x _ => rfl

/-! ### Image laws -/

lemma ex_map (f : α → β) (r : Rnd α) (φ : β → ℝ) : ex (map f r) φ = ex r (φ ∘ f) := by
  unfold map; rw [ex_bind]; rfl

lemma ecost_map' (f : α → β) (r : Rnd α) : ecost (map f r) = ecost r := by
  unfold map; rw [ecost_bind]; simp only [ecost_ret, ex_const, add_zero]

lemma prob_map (f : α → β) (r : Rnd α) (P : β → Prop) : prob (map f r) P = prob r (P ∘ f) := by
  unfold prob; rw [ex_map]; rfl

end Rnd

open Rnd

/-! ### Computable products of options -/

/-- **All entries are present**, decided by enumeration. -/
def allSomeD {ι β : Type} [Fintype ι] (f : ι → Option β) : Option (ι → β) :=
  if h : ∀ i, (f i).isSome then some fun i => (f i).get (h i) else none

lemma allSomeD_eq {ι β : Type} [Fintype ι] (f : ι → Option β) : allSomeD f = allSome f := by
  classical
  unfold allSomeD allSome
  by_cases h : ∀ i, (f i).isSome
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]

lemma allSome_map {ι β γ : Type} (g : β → γ) (f : ι → Option β) :
    allSome (fun i => (f i).map g) = (allSome f).map fun φ i => g (φ i) := by
  classical
  cases h : allSome f with
  | some φ =>
    have hφ := allSome_eq_some h
    have hs : ∀ i, ((f i).map g).isSome := fun i => by rw [hφ i]; rfl
    unfold allSome
    rw [dif_pos hs]
    simp only [Option.map_some, Option.some.injEq]
    funext i
    simp [hφ i]
  | none =>
    obtain ⟨i, hi⟩ := allSome_eq_none h
    have hs : ¬ ∀ i, ((f i).map g).isSome := fun hs => by
      have := hs i; rw [hi] at this; exact absurd this (by simp)
    unfold allSome
    rw [dif_neg hs]
    rfl

/-! ### The executed basis search -/

open Round Sec5 Depth

section Search

variable {l : ℕ} (hl : 4095 ≤ l) (F : SeedFamily l)

/-- **Explicit targets and the executed node test.** `T h`: the explicit targets at height `h`,
`rep h X A`: `X` represents the target `A`, with the canonical representation `canon h A`
(unique: `rep_canon`); `test h X sd`: the counted node test at the seed pair `sd`, returning the
decision of `NodeOK`, the node data (bases) and the explicit child targets. -/
structure XSearch where
  /-- The heights of the nodes below which the tests are executed. -/
  top : ℕ
  /-- The explicit targets at height `h`. -/
  T : ℕ → Type
  /-- The explicit data of a node at height `h + 1`. -/
  ND : ℕ → Type
  /-- The representation of targets. -/
  rep : ∀ h, T h → Mat (shp l) h → Prop
  /-- The canonical representation. -/
  canon : ∀ h, Mat (shp l) h → T h
  rep_canon : ∀ h X A, rep h X A → X = canon h A
  /-- The executed node test. -/
  test : ∀ h, T (h + 1) → SeedPair F h → Exec.Cnt (Bool × ND h × (Cell (shp l) h → T h))
  test_ok : ∀ h X A sd, h < top → rep (h + 1) X A → (test h X sd).val.1 = bdec (NodeOK hl F A sd)
  test_child : ∀ h X A sd, h < top → rep (h + 1) X A → ∀ c,
    rep h ((test h X sd).val.2.2 c) (tgt (alS l) (nodeT hl sd) A c)

variable {hl F} (O : XSearch hl F)

/-- **The explicit searched tree**: seed pairs, node data and explicit leaf targets. -/
def XT : ℕ → Type
  | 0 => O.T 0
  | h + 1 => SeedPair F h × O.ND h × (Cell (shp l) h → XT h)

/-- The tree of seeds of an explicit tree. -/
def forget : (h : ℕ) → XT O h → STree F h
  | 0, _ => ()
  | h + 1, x => (x.1, fun c => forget h (x.2.2 c))

/-- **An explicit tree represents the targets below `A`**: node data from the executed test at
the canonical representation, leaf targets representing the targets of the cells. -/
def TreeRep : (h : ℕ) → XT O h → Mat (shp l) h → Prop
  | 0, x, A => O.rep 0 x A
  | h + 1, x, A => x.2.1 = (O.test h (O.canon (h + 1) A) x.1).val.2.1 ∧
      ∀ c, TreeRep h (x.2.2 c) (tgt (alS l) (nodeT hl x.1) A c)

/-- The canonical explicit tree of a tree of seeds below a target. -/
noncomputable def canonTree : (h : ℕ) → STree F h → Mat (shp l) h → XT O h
  | 0, _, A => O.canon 0 A
  | h + 1, S, A => (S.1, (O.test h (O.canon (h + 1) A) S.1).val.2.1,
      fun c => canonTree h (S.2 c) (tgt (alS l) (nodeT hl S.1) A c))

lemma canonTree_eq : ∀ (h : ℕ) (x : XT O h) (A : Mat (shp l) h), TreeRep O h x A →
    x = canonTree O h (forget O h x) A
  | 0, x, A, hx => O.rep_canon 0 x A hx
  | h + 1, x, A, hx => by
    obtain ⟨sd, nd, ch⟩ := x
    obtain ⟨h1, h2⟩ := hx
    dsimp only at h1 h2
    subst h1
    show (sd, _, ch) = (sd, _, fun c => canonTree O h (forget O h (ch c)) _)
    congr 2
    funext c
    exact canonTree_eq h (ch c) _ (h2 c)

/-- **The charge of a draw**: the count of the executed node test at the canonical
representation. -/
def tcO (h : ℕ) (A : Mat (shp l) (h + 1)) (sd : SeedPair F h) : ℕ :=
  (O.test h (O.canon (h + 1) A) sd).cost

/-- **One executed draw at a node**: fresh seeds, the executed node test charged its count. -/
def nodeDrawX (h : ℕ) (X : O.T (h + 1)) :
    Rnd (SeedPair F h × (Bool × O.ND h × (Cell (shp l) h → O.T h))) :=
  Rnd.bind (pairR (bitsR (F.r h)) (bitsR (F.r h))) fun sd =>
    let c := O.test h X sd
    tick c.cost (ret (sd, c.val))

/-- **The executed basis search** with at most `m` draws per node. -/
def searchX (m : ℕ) : (h : ℕ) → O.T h → Rnd (Option (XT O h))
  | 0, X => ret (some X)
  | h + 1, X => Rnd.bind (retry (nodeDrawX O h X) (fun p => p.2.1) m) fun o => match o with
    | none => ret none
    | some p => Rnd.bind (piR fun c => searchX m h (p.2.2.2 c)) fun r =>
        ret ((allSomeD r).map fun φ => ((p.1, p.2.2.1, φ) : XT O (h + 1)))

lemma outs_nodeDrawX {h : ℕ} {X : O.T (h + 1)} {p} (hp : Outs (nodeDrawX O h X) p) :
    p.2 = (O.test h X p.1).val := by
  unfold nodeDrawX at hp
  rw [outs_bind] at hp
  obtain ⟨sd, -, h2⟩ := hp
  simp only [outs_tick, outs_ret] at h2
  subst h2
  rfl

lemma map_nodeDrawX {h : ℕ} {X : O.T (h + 1)} {A : Mat (shp l) (h + 1)} (hX : O.rep (h + 1) X A) :
    map Prod.fst (nodeDrawX O h X) = nodeDraw F (tcO O) h A := by
  unfold nodeDrawX nodeDraw
  rw [map_bind]
  congr 1
  funext sd
  show tick _ (ret sd) = tick _ (ret sd)
  rw [tcO, ← O.rep_canon _ X A hX]

/-- **The executed search simulates the search** with the charge `tcO`. -/
theorem sim_search (m : ℕ) : ∀ (h : ℕ) (X : O.T h) (A : Mat (shp l) h), h ≤ O.top →
    O.rep h X A → map (Option.map (forget O h)) (searchX O m h X) = search hl F (tcO O) m h A
  | 0, X, A, _, _ => rfl
  | h + 1, X, A, hh, hX => by
    show map _ (Rnd.bind (retry (nodeDrawX O h X) (fun p => p.2.1) m) _) =
      Rnd.bind (retry (nodeDraw F (tcO O) h A) (fun sd => bdec (NodeOK hl F A sd)) m) _
    refine bind_sim' (retry_sim (map_nodeDrawX O hX) (fun p hp => ?_) m) fun o ho => ?_
    · rw [outs_nodeDrawX O hp]; exact O.test_ok h X A p.1 hh hX
    · cases o with
      | none => rfl
      | some p =>
        have hp := (outs_retry_some _ _ m p ho).1
        have hp2 := outs_nodeDrawX O hp
        obtain ⟨sd, b, nd, ch⟩ := p
        simp only at hp2
        show map _ (Rnd.bind (piR fun c => searchX O m h (ch c)) _) =
          Rnd.bind (piR fun c => search hl F (tcO O) m h (tgt (alS l) (nodeT hl sd) A c)) _
        have hch : ∀ c, O.rep h (ch c) (tgt (alS l) (nodeT hl sd) A c) := by
          intro c
          have := O.test_child h X A sd hh hX c
          rwa [← hp2] at this
        have e : (piR fun c => search hl F (tcO O) m h (tgt (alS l) (nodeT hl sd) A c)) =
            map (fun r c => Option.map (forget O h) (r c)) (piR fun c => searchX O m h (ch c)) := by
          rw [piR_map]
          congr 1
          funext c
          exact (sim_search m h (ch c) _ (by omega) (hch c)).symm
        rw [e]
        refine bind_sim _ _ fun r _ => ?_
        show ret _ = ret _
        congr 1
        rw [allSomeD_eq, allSome_map, Option.map_map, Option.map_map]
        rfl

/-- **Every explicit tree returned by the executed search represents the targets.** -/
theorem outs_searchX (m : ℕ) : ∀ (h : ℕ) (X : O.T h) (A : Mat (shp l) h) (x : XT O h),
    h ≤ O.top → O.rep h X A → Outs (searchX O m h X) (some x) → TreeRep O h x A
  | 0, X, A, x, _, hX, hx => by
    simp only [searchX, outs_ret, Option.some.injEq] at hx
    subst hx; exact hX
  | h + 1, X, A, x, hh, hX, hx => by
    simp only [searchX] at hx
    rw [outs_bind] at hx
    obtain ⟨o, ho, h2⟩ := hx
    cases o with
    | none => simp at h2
    | some p =>
      have hp := (outs_retry_some _ _ m p ho).1
      have hp2 := outs_nodeDrawX O hp
      obtain ⟨sd, b, nd, ch⟩ := p
      simp only at hp2 h2
      rw [outs_bind] at h2
      obtain ⟨r, hr, h3⟩ := h2
      rw [outs_ret] at h3
      cases hall : allSomeD r with
      | none => rw [hall] at h3; simp at h3
      | some φ =>
        rw [hall] at h3
        simp only [Option.map_some, Option.some.injEq] at h3
        subst h3
        have hch : ∀ c, O.rep h (ch c) (tgt (alS l) (nodeT hl sd) A c) := by
          intro c
          have := O.test_child h X A sd hh hX c
          rwa [← hp2] at this
        refine ⟨?_, fun c => ?_⟩
        · rw [← O.rep_canon _ X A hX]
          exact (congrArg (fun v => v.2.1) hp2)
        · rw [allSomeD_eq] at hall
          have h4 := Rnd.outs_piR _ r hr c
          rw [allSome_eq_some hall c] at h4
          exact outs_searchX m h _ _ _ (by omega) (hch c) h4

end Search

/-! ### The executed stages -/

section Stages

variable {l : ℕ} {hl : 4095 ≤ l} {F : SeedFamily l} (O : XSearch hl F)

/-- **The executed attempt, root test and residual.** `drawX`: the leaf draw from the explicit
tree (equal to `drawOm`); `post x X ω`: the counted computation of the root test, the
generated description and the explicit actual block; `canonB`: the canonical explicit block of
a description; `resid`: the counted residual update; `Q`: an invariant of the targets along the
stages (within the root envelope, preserved by the stages). -/
structure XStage where
  /-- The root height is within the executed tests. -/
  top_le : kk l + 1 ≤ O.top
  /-- The explicit blocks. -/
  BX : Type
  /-- The invariant of the root targets. -/
  Q : Mat (shp l) (kk l + 1) → Prop
  Q_env : ∀ A, Q A → ‖A‖ ≤ 2⁻¹ ^ 10
  Q_next : ∀ (tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ)
    (ac : STree F (kk l + 1) → Mat (shp l) (kk l + 1) → Om (shp l) (kk l + 1) → ℕ) (m : ℕ) A x,
    Q A → Outs (stage hl F tc ac m A) (some x) → Q (nextT hl F A x)
  /-- The executed leaf draw. -/
  drawX : XT O (kk l + 1) → Rnd (Om (shp l) (kk l + 1))
  drawX_eq : ∀ x A, TreeRep O (kk l + 1) x A →
    drawX x = drawOm (gS l) (kk l + 1) (basesT hl _ (forget O _ x)) A
  /-- The executed attempt: root test, description and block. -/
  post : XT O (kk l + 1) → O.T (kk l + 1) → Om (shp l) (kk l + 1) →
    Exec.Cnt (Bool × FDesc F (kk l + 1) × BX)
  post_ok : ∀ x X A ω, TreeRep O (kk l + 1) x A → O.rep _ X A →
    LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget O _ x)) A →
    (post x X ω).val.1 = bdec (RootOK hl F (forget O _ x) A ω)
  post_desc : ∀ x X A ω, TreeRep O (kk l + 1) x A → O.rep _ X A →
    (post x X ω).val.2.1 = genD hl (gS l) (kk l + 1) (forget O _ x) A ω
  /-- The canonical explicit block of a description. -/
  canonB : FDesc F (kk l + 1) → BX
  post_blk : ∀ x X A ω, TreeRep O (kk l + 1) x A → O.rep _ X A →
    LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ (forget O _ x)) A →
    (post x X ω).val.2.2 = canonB (post x X ω).val.2.1
  /-- The executed residual update. -/
  resid : O.T (kk l + 1) → BX → Exec.Cnt (O.T (kk l + 1))
  resid_rep : ∀ X A x, O.rep _ X A → Q (nextT hl F A x) →
    O.rep _ (resid X (canonB x)).val (nextT hl F A x)

variable {O} (G : XStage O)

/-- **The charge of an attempt**: the count of the executed attempt at the canonical data. -/
noncomputable def acO (S : STree F (kk l + 1)) (A : Mat (shp l) (kk l + 1))
    (ω : Om (shp l) (kk l + 1)) : ℕ :=
  (G.post (canonTree O _ S A) (O.canon _ A) ω).cost

/-- **The charge of a residual update**: its count at the canonical data. -/
noncomputable def rcO (A : Mat (shp l) (kk l + 1)) (x : FDesc F (kk l + 1)) : ℕ :=
  (G.resid (O.canon _ A) (G.canonB x)).cost

/-- **One executed attempt**: a fresh leaf draw, then the executed root test, description and
block, charged their count. -/
def attemptX (x : XT O (kk l + 1)) (X : O.T (kk l + 1)) :
    Rnd (Om (shp l) (kk l + 1) × (Bool × FDesc F (kk l + 1) × G.BX)) :=
  Rnd.bind (G.drawX x) fun ω =>
    let v := G.post x X ω
    tick v.cost (ret (ω, v.val))

/-- **One executed stage**: the executed search, then local re-rounding until the executed root
test passes; returns the description and its explicit block. -/
def stageX (m : ℕ) (X : O.T (kk l + 1)) : Rnd (Option (FDesc F (kk l + 1) × G.BX)) :=
  Rnd.bind (searchX O m _ X) fun o => match o with
  | none => ret none
  | some x => Rnd.bind (retry (attemptX G x X) (fun p => p.2.1) m) fun o' => match o' with
    | none => ret none
    | some p => ret (some (p.2.2.1, p.2.2.2))

/-- **The executed stages**: each target is the executed residual of the previous one. -/
def stagesX (m : ℕ) : (P : ℕ) → O.T (kk l + 1) → Rnd (Option (List (FDesc F (kk l + 1))))
  | 0, _ => ret (some [])
  | P + 1, X => Rnd.bind (stageX G m X) fun o => match o with
    | none => ret none
    | some p =>
      let Y := G.resid X p.2
      tick Y.cost (Rnd.bind (stagesX m P Y.val) fun r => ret (r.map (p.1 :: ·)))

lemma outs_attemptX {x : XT O (kk l + 1)} {X : O.T (kk l + 1)} {p} (hp : Outs (attemptX G x X) p) :
    p.2 = (G.post x X p.1).val := by
  unfold attemptX at hp
  rw [outs_bind] at hp
  obtain ⟨ω, -, h2⟩ := hp
  simp only [outs_tick, outs_ret] at h2
  subst h2
  rfl

/-- The search below a target of the invariant returns trees with the leaf envelope. -/
lemma leafTau_of_outs {tc : ∀ h, Mat (shp l) (h + 1) → SeedPair F h → ℕ} {m : ℕ}
    {A : Mat (shp l) (kk l + 1)} (hA : ‖A‖ ≤ 2⁻¹ ^ 10) {S : STree F (kk l + 1)}
    (hS : Outs (search hl F tc m (kk l + 1) A) (some S)) :
    LeafTau (alS l) (tauS l 0) (kk l + 1) (basesT hl _ S) A := by
  obtain ⟨hn, hτ⟩ := env_root hA
  exact (search_sound hl F tc m _ A S hn hτ hS).2

/-- **The executed stage simulates the stage** with the charges `tcO`, `acO`. -/
theorem sim_stage (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) :
    map (Option.map Prod.fst) (stageX G m X) = stage hl F (tcO O) (acO G) m A := by
  unfold stageX stage
  refine bind_sim' (sim_search O m _ X A G.top_le hX) fun o ho => ?_
  cases o with
  | none => rfl
  | some x =>
    have hT := outs_searchX O m _ X A x G.top_le hX ho
    have hS : Outs (search hl F (tcO O) m (kk l + 1) A) (some (forget O _ x)) := by
      rw [← sim_search O m _ X A G.top_le hX]
      exact outs_map_of ho
    have hτ := leafTau_of_outs hA hS
    have hcx := canonTree_eq O _ x A hT
    have hcX := O.rep_canon _ X A hX
    show map _ (Rnd.bind (retry (attemptX G x X) (fun p => p.2.1) m) _) =
      Rnd.bind (rootLoop hl F (acO G) m (forget O _ x) A) _
    have hatt : map Prod.fst (attemptX G x X) = attempt hl F (acO G) (forget O _ x) A := by
      unfold attemptX attempt
      rw [map_bind, G.drawX_eq x A hT]
      congr 1
      funext ω
      show tick _ (ret ω) = tick _ (ret ω)
      rw [acO, ← hcx, ← hcX]
    refine bind_sim' (retry_sim hatt (fun p hp => ?_) m) fun o' ho' => ?_
    · rw [outs_attemptX G hp]
      exact G.post_ok x X A p.1 hT hX hτ
    · cases o' with
      | none => rfl
      | some p =>
        have hp := (outs_retry_some _ _ m p ho').1
        have hp2 := outs_attemptX G hp
        show Rnd.ret _ = Rnd.ret _
        congr 1
        show some p.2.2.1 = some _
        rw [hp2, G.post_desc x X A p.1 hT hX]

/-- **The block returned by the executed stage is the canonical block of its description.** -/
theorem outs_stageX (m : ℕ) {X : O.T (kk l + 1)} {A : Mat (shp l) (kk l + 1)}
    (hX : O.rep _ X A) (hA : ‖A‖ ≤ 2⁻¹ ^ 10) {p : FDesc F (kk l + 1) × G.BX}
    (hp : Outs (stageX G m X) (some p)) : p.2 = G.canonB p.1 := by
  unfold stageX at hp
  rw [outs_bind] at hp
  obtain ⟨o, ho, h2⟩ := hp
  cases o with
  | none => simp at h2
  | some x =>
    have hT := outs_searchX O m _ X A x G.top_le hX ho
    have hS : Outs (search hl F (tcO O) m (kk l + 1) A) (some (forget O _ x)) := by
      rw [← sim_search O m _ X A G.top_le hX]
      exact outs_map_of ho
    have hτ := leafTau_of_outs hA hS
    simp only at h2
    rw [outs_bind] at h2
    obtain ⟨o', ho', h3⟩ := h2
    cases o' with
    | none => simp at h3
    | some q =>
      simp only [outs_ret, Option.some.injEq] at h3
      subst h3
      have hq := outs_attemptX G (outs_retry_some _ _ m q ho').1
      show q.2.2.2 = G.canonB q.2.2.1
      rw [hq]
      exact G.post_blk x X A q.1 hT hX hτ

/-- **The executed stages are the stages** with the charges `tcO`, `acO`, `rcO`, from every
target of the invariant. -/
theorem sim_stages (m : ℕ) : ∀ (P : ℕ) (X : O.T (kk l + 1)) (A : Mat (shp l) (kk l + 1)),
    O.rep _ X A → G.Q A → stagesX G m P X = stages hl F (tcO O) (acO G) (rcO G) m P A
  | 0, _, _, _, _ => rfl
  | P + 1, X, A, hX, hQ => by
    have hA := G.Q_env A hQ
    have e := sim_stage G m hX hA
    show Rnd.bind (stageX G m X) _ = Rnd.bind (stage hl F (tcO O) (acO G) m A) _
    rw [← e]
    have h1 := Rnd.map_id' (Rnd.bind (stageX G m X) fun o => match o with
      | none => ret none
      | some p =>
        let Y := G.resid X p.2
        tick Y.cost (Rnd.bind (stagesX G m P Y.val) fun r => ret (r.map (p.1 :: ·))))
    rw [← h1]
    refine bind_sim _ _ fun o ho => ?_
    cases o with
    | none => rfl
    | some p =>
      have hb := outs_stageX G m hX hA ho
      have hx : Outs (stage hl F (tcO O) (acO G) m A) (some p.1) := by
        rw [← e]; exact outs_map_of ho
      have hQ' := G.Q_next _ _ m A p.1 hQ hx
      have hY : O.rep _ (G.resid X p.2).val (nextT hl F A p.1) := by
        rw [hb]; exact G.resid_rep X A p.1 hX hQ'
      show map (fun a => a) (tick _ (Rnd.bind (stagesX G m P (G.resid X p.2).val) _)) =
        tick (rcO G A p.1) (Rnd.bind (stages hl F (tcO O) (acO G) (rcO G) m P (nextT hl F A p.1)) _)
      rw [Rnd.map_id', sim_stages m P _ _ hY hQ', rcO, hb, ← O.rep_canon _ X A hX]

end Stages

end Algo

end Graded
