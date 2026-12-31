import GradedSynthesis.Prob.Sampler
import GradedSynthesis.Prob.Hoeffding
import GradedSynthesis.Sec11.Uni.Coins
import GradedSynthesis.Sec5.Tree

/-!
# The coin rule of the pilot sampler has the law `pilLaw` (Section 5)

`Prob/Sampler.lean` defines the law of the kept trial directly by the weights `gw` of
Eq. (13) (`geoLaw`, `pilLaw`). This file proves that the capped fair-coin rule of the
manuscript's sampler produces exactly these weights and this law.

* The coins: `H` independent fair coins `c 0, …, c (H-1)` (`coinLaw H`); `c t = true` is heads
  after trial `t`, which keeps trial `t`. The kept index is the first heads, or `H` if there is
  none: `firstOne H c` (`Sec11/Uni/Coins.lean`).
* **Index law** (`E_coins_firstOne`): `firstOne H c = K` with probability `2^{-(K+1)}` for
  `K < H` and `2^{-H}` for `K = H`, i.e. with the weights `gw H K` of Eq. (13).
* **The process** (the device of the manuscript's proof of Eq. (15)): the trials `0, …, H`
  are run regardless of the coins (`chainLaw kern rem H (H + 1)`), independently of the coins
  (`runLaw`, a product law). `keptOf` reads off the kept index `K = firstOne H c`, the `K`
  pilots before it (`Chain.take`) and the sample of trial `K`.
* **Process law** (`E_runLaw_keptOf`): `keptOf` has the law of `pilLaw` followed by a fresh trial at
  the resulting correction, the law under which `EM_vterm` is stated; in particular the pilot
  data has the law `pilLaw` (`E_runLaw_pil`) and the virtual birth of the coin process has mean
  exactly zero (`EM_vterm_coins`).
* **Every node above the leaves** (`Sec5.E_law_succ_coins`): `Sec5.law D (k + 1) A` is this
  law with the node's kernel of trials, so the program sample at every node of height `k + 1`
  has the law of what the coin rule keeps.

Section, lemma and equation numbers in this module refer to the description of the construction
with a cubic amplification step (docs/CUBIC_CONSTRUCTION.md), not to the paper.
-/

open Matrix
open scoped BigOperators

namespace Graded

/-! ### Prefixes of histories -/

/-- The first `K` trials of a history of `t ≥ K` trials. -/
def Chain.take {Tr : Type} (K : ℕ) : (t : ℕ) → K ≤ t → Chain Tr t → Chain Tr K
  | 0, h, π => cast (congrArg (Chain Tr) (by omega : 0 = K)) π
  | t + 1, h, π =>
    if e : K = t + 1 then cast (congrArg (Chain Tr) e.symm) π else Chain.take K t (by omega) π.1

lemma Chain.take_self {Tr : Type} (K : ℕ) (π : Chain Tr K) : Chain.take K K le_rfl π = π := by
  cases K with
  | zero => rfl
  | succ K => rw [Chain.take, dif_pos rfl]; rfl

lemma Chain.take_succ {Tr : Type} {K t : ℕ} (h : K ≤ t) (π : Chain Tr (t + 1)) :
    Chain.take K (t + 1) (Nat.le_succ_of_le h) π = Chain.take K t h π.1 := by
  rw [Chain.take, dif_neg (by omega)]

/-! ### The coins -/

/-- `H` independent fair coins. -/
noncomputable def coinLaw (H : ℕ) : FinLaw (Fin H → Bool) := FinLaw.pi fun _ : Fin H => bern (1 / 2)

lemma coinLaw_w (H : ℕ) (c : Fin H → Bool) : (coinLaw H).w c = (1 / 2) ^ H := by
  have h : ∀ b : Bool, (bern (1 / 2)).w b = 1 / 2 := by
    intro b; cases b <;> norm_num [bern]
  show ∏ i, (bern (1 / 2)).w (c i) = _
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The capped first-heads index has the weights `gw` of Eq. (13) (module-valued form). -/
lemma sum_coinLaw_firstOne {M : Type*} [AddCommGroup M] [Module ℝ M] (H : ℕ) (φ : ℕ → M) :
    ∑ c, (coinLaw H).w c • φ (firstOne H c) = ∑ K : Fin (H + 1), gw H K • φ K := by
  simp_rw [coinLaw_w]
  rw [← Finset.smul_sum, sum_firstOne, Fin.sum_univ_eq_sum_range (fun K => gw H K • φ K) (H + 1),
    Finset.sum_range_succ, gw_last, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := Finset.mem_range.1 hq
  rw [gw_of_lt hq', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have e : ((1 : ℝ) / 2) ^ H = (1 / 2) ^ (q + 1) * (1 / 2) ^ (H - q - 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : ((1 : ℝ) / 2) ^ (H - q - 1) * 2 ^ (H - q - 1) = 1 := by
    rw [← mul_pow]; norm_num
  push_cast
  rw [e, mul_assoc, h2, mul_one]

/-- **The index law of the coin rule.** For `H` independent fair coins, the index of the first
heads (`H` if there is none) is `K` with probability `gw H K`: `2^{-(K+1)}` for `K < H`, `2^{-H}`
for `K = H`. -/
theorem E_coins_firstOne (H : ℕ) (f : ℕ → ℝ) :
    (coinLaw H).E (fun c => f (firstOne H c)) = ∑ K : Fin (H + 1), gw H K * f K := by
  simpa only [FinLaw.E, smul_eq_mul] using sum_coinLaw_firstOne H f

section Process

variable {Tr : Type} [Fintype Tr] {m n : Type*}
variable (kern : Matrix m n ℂ → FinLaw Tr) (rem : Matrix m n ℂ → Tr → Matrix m n ℂ) (H : ℕ)

/-- The coin process: `H` fair coins and, independently, the trials `0, …, H` run regardless of
the coins (each drawn from the kernel at its correction). -/
noncomputable def runLaw : FinLaw ((Fin H → Bool) × Chain Tr (H + 1)) :=
  FinLaw.prod (coinLaw H) (chainLaw kern rem H (H + 1))

/-- What the coin process keeps: the index `K` of the first heads (`H` if none), the `K` pilots
before it, and the sample of trial `K`. -/
def keptOf {H : ℕ} (x : (Fin H → Bool) × Chain Tr (H + 1)) : Pil Tr H × Tr :=
  (⟨⟨firstOne H x.1, Nat.lt_succ_of_le (firstOne_le H x.1)⟩,
      (Chain.take (firstOne H x.1 + 1) (H + 1) (Nat.succ_le_succ (firstOne_le H x.1)) x.2).1⟩,
    (Chain.take (firstOne H x.1 + 1) (H + 1) (Nat.succ_le_succ (firstOne_le H x.1)) x.2).2)

/-- Marginal of the history law on its first `K` trials. -/
lemma sum_chainLaw_take {M : Type*} [AddCommGroup M] [Module ℝ M] {K : ℕ} :
    ∀ (t : ℕ) (h : K ≤ t) (g : Chain Tr K → M),
      ∑ π, (chainLaw kern rem H t).w π • g (Chain.take K t h π) =
        ∑ π, (chainLaw kern rem H K).w π • g π := by
  intro t
  induction t with
  | zero =>
    intro h g
    obtain rfl : K = 0 := by omega
    simp only [Chain.take_self]
  | succ t ih =>
    intro h g
    by_cases hK : K = t + 1
    · subst hK
      simp only [Chain.take_self]
    · have hK' : K ≤ t := by omega
      simp only [Chain.take_succ hK']
      have hw : ∀ π : Chain Tr (t + 1), (chainLaw kern rem H (t + 1)).w π =
          (kern (shiftSeq rem H t π.1)).w π.2 * (chainLaw kern rem H t).w π.1 := fun π => by
        show (chainLaw kern rem H t).w π.1 * (kern (shiftSeq rem H t π.1)).w π.2 = _
        ring
      simp only [hw, mul_smul]
      rw [show (∑ π : Chain Tr (t + 1), (kern (shiftSeq rem H t π.1)).w π.2 •
          (chainLaw kern rem H t).w π.1 • g (Chain.take K t hK' π.1)) =
          ∑ π : Chain Tr t × Tr, (kern (shiftSeq rem H t π.1)).w π.2 •
          (chainLaw kern rem H t).w π.1 • g (Chain.take K t hK' π.1) from rfl,
        Fintype.sum_prod_type]
      simp only [← Finset.sum_smul, FinLaw.sum_one, one_smul]
      exact ih hK' g

/-- **The coin process has the sampler's law** (module-valued form). -/
theorem sum_runLaw_keptOf {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Pil Tr H × Tr → M) :
    ∑ x, (runLaw kern rem H).w x • f (keptOf x) =
      ∑ y, (FinLaw.bind (pilLaw kern rem H) (fun κ => kern (shiftSeq rem H κ.1 κ.2))).w y • f y := by
  classical
  -- what is kept when the first heads is at `K`
  let G : (K : ℕ) → K ≤ H → Chain Tr (H + 1) → Pil Tr H × Tr := fun K hK π =>
    (⟨⟨K, Nat.lt_succ_of_le hK⟩, (Chain.take (K + 1) (H + 1) (Nat.succ_le_succ hK) π).1⟩,
      (Chain.take (K + 1) (H + 1) (Nat.succ_le_succ hK) π).2)
  let φ : ℕ → M := fun K =>
    if hK : K ≤ H then ∑ π, (chainLaw kern rem H (H + 1)).w π • f (G K hK π) else 0
  -- the coins and the trials are independent
  have h1 : ∑ x, (runLaw kern rem H).w x • f (keptOf x) =
      ∑ c, (coinLaw H).w c • φ (firstOne H c) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [φ, dif_pos (firstOne_le H c), Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← mul_smul]
    rfl
  -- the trials kept at a fixed index
  have h2 : ∀ K : Fin (H + 1), φ K =
      ∑ π : Chain Tr K, ∑ ω : Tr, ((chainLaw kern rem H K).w π *
        (kern (shiftSeq rem H K π)).w ω) • f (⟨K, π⟩, ω) := by
    intro K
    simp only [φ, dif_pos (Nat.le_of_lt_succ K.isLt), G]
    rw [sum_chainLaw_take kern rem H (H + 1) (Nat.succ_le_succ (Nat.le_of_lt_succ K.isLt))
      (fun π : Chain Tr ((K : ℕ) + 1) => f (⟨K, π.1⟩, π.2))]
    exact Fintype.sum_prod_type _
  rw [h1, sum_coinLaw_firstOne, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [h2 K, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_smul]
  show _ = ((gw H K * (chainLaw kern rem H K).w π) * (kern (shiftSeq rem H K π)).w ω) • _
  rw [mul_assoc]

/-- **The coin rule produces the sampler's law.** With the trials run regardless of the coins and
independently of them, the kept index, the pilots before it and the kept trial have the law of
`pilLaw` followed by a fresh trial at the resulting correction. -/
theorem E_runLaw_keptOf (f : Pil Tr H × Tr → ℝ) :
    (runLaw kern rem H).E (fun x => f (keptOf x)) =
      (FinLaw.bind (pilLaw kern rem H) (fun κ => kern (shiftSeq rem H κ.1 κ.2))).E f := by
  simpa only [FinLaw.E, smul_eq_mul] using sum_runLaw_keptOf kern rem H f

/-- **The pilot data of the coin process has the law `pilLaw`.** -/
theorem E_runLaw_pil (f : Pil Tr H → ℝ) :
    (runLaw kern rem H).E (fun x => f (keptOf x).1) = (pilLaw kern rem H).E f := by
  rw [E_runLaw_keptOf kern rem H (fun y => f y.1), FinLaw.E_bind]
  simp only [FinLaw.E_const]

/-- **Cancellation for the coin process**: the virtual birth of the trial kept by the coins has
mean exactly zero (`EM_vterm`, transported by `sum_runLaw_keptOf`). -/
theorem EM_vterm_coins :
    (runLaw kern rem H).EM (fun x => vterm rem H (keptOf x)) = 0 := by
  rw [← EM_vterm kern rem H]
  unfold FinLaw.EM
  simp only [Complex.coe_smul]
  exact sum_runLaw_keptOf kern rem H (vterm rem H)

end Process

/-! ### Every node of the program law above the leaves -/

namespace Sec5

variable {sh : Shape} (D : Data sh)

/-- **The program law at a node is the law of the coin process.** At a node of height `k + 1`
with prescribed target `A`, the program sample (pilot data, then the kept trial's children)
has the law of what the coin rule keeps, with the node's kernel of trials `kernW` and remainder
`remW` and `sh.H k` allowed pilots. -/
theorem E_law_succ_coins (k : ℕ) (A : Mat sh (k + 1)) (f : Samp sh (k + 1) → ℝ) :
    (law D (k + 1) A).E f =
      (runLaw (kernW D k (law D k) A) (remW D k (blk D k) A) (sh.H k)).E (fun x => f (keptOf x)) :=
  (E_runLaw_keptOf _ _ _ f).symm

end Sec5

end Graded
