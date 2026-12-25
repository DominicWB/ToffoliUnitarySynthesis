import GradedSynthesis.Bank.Benes
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Powerset

/-!
# The routing graph of Lemma 9.3

To each of the `R` bank positions assign three neighbours among the `B` intermediate positions.
**`exists_hallGraph`**: if `30 R h ≤ B²`, some assignment satisfies Hall's condition for every set
of at most `h` bank positions (`HallTo h nbr`: such a set has at least as many neighbours).

Proof (the manuscript's union bound, in counting form). A singleton always has a neighbour. If a
set `s` of `l ≥ 2` positions fails, its neighbours lie in some set `T` of `l` intermediate
positions. For fixed `s, T` exactly `l^{3l} B^{3(R−l)}` of the `B^{3R}` assignments do this, so the
failing assignments number at most `Σ_{l=2}^{h} C(R,l) C(B,l) l^{3l} B^{3(R−l)}`. With
`C(n,l) ≤ n^l/l!` and `l^l ≤ 3^l l!` (`l^l/l! ≤ e^l`), the `l`-th term is at most
`(9 R l/B²)^l B^{3R} ≤ (3/10)^l B^{3R}`, and the sum is below `B^{3R}`.

**`exists_assign`**: Hall's theorem then assigns distinct intermediate positions to the
destinations of every list of `h` distinct bank positions, one link per destination, and the
assignment extends to a permutation of the intermediate positions taking prescribed source
positions to the assigned ones.
-/

open Finset

namespace Graded

namespace Bank

variable {R : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- The neighbours of a set of bank positions. -/
def nbhd (nbr : Fin R → Fin 3 → β) (s : Finset (Fin R)) : Finset β :=
  s.biUnion fun r => univ.image (nbr r)

/-- Hall's condition for every set of at most `h` bank positions. -/
def HallTo (h : ℕ) (nbr : Fin R → Fin 3 → β) : Prop :=
  ∀ s : Finset (Fin R), s.card ≤ h → s.card ≤ (nbhd nbr s).card

/-- The assignments whose positions in `s` all have their neighbours in `T`. -/
noncomputable def inSet (s : Finset (Fin R)) (T : Finset β) : Finset (Fin R → Fin 3 → β) :=
  Fintype.piFinset fun r : Fin R =>
    if r ∈ s then Fintype.piFinset (fun _ : Fin 3 => T) else (univ : Finset (Fin 3 → β))

lemma card_inSet (s : Finset (Fin R)) (T : Finset β) :
    (inSet s T).card = (T.card ^ 3) ^ s.card * (Fintype.card β ^ 3) ^ (R - s.card) := by
  classical
  rw [inSet, Fintype.card_piFinset]
  have h1 : ∀ r : Fin R, ((if r ∈ s then Fintype.piFinset (fun _ : Fin 3 => T)
      else (univ : Finset (Fin 3 → β))).card) =
      if r ∈ s then T.card ^ 3 else Fintype.card β ^ 3 := by
    intro r
    split_ifs
    · rw [Fintype.card_piFinset]; simp
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
  simp_rw [h1]
  rw [prod_ite, prod_const, prod_const]
  have h2 : (univ.filter fun r : Fin R => r ∈ s) = s := by ext r; simp
  have h3 : (univ.filter fun r : Fin R => r ∉ s).card = R - s.card := by
    have : (univ.filter fun r : Fin R => r ∉ s) = sᶜ := by ext r; simp
    rw [this, card_compl, Fintype.card_fin]
  rw [h2, h3]

/-- The key estimate `C(R,l) C(B,l) l^{3l} ≤ (3/10)^l B^{3l}` for `30 R l ≤ B²`. -/
lemma term_le (B : ℕ) (l : ℕ) (hl : 30 * R * l ≤ B ^ 2) :
    ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l) ≤
      (3 / 10 : ℝ) ^ l * (B : ℝ) ^ (3 * l) := by
  have hR := Nat.choose_le_pow_div (α := ℝ) l R
  have hB := Nat.choose_le_pow_div (α := ℝ) l B
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  -- `l^l ≤ 3^l l!`
  have hll : (l : ℝ) ^ l ≤ 3 ^ l * l.factorial := by
    have h1 := Real.pow_div_factorial_le_exp (l : ℝ) (Nat.cast_nonneg l) l
    have h2 : Real.exp (l : ℝ) ≤ 3 ^ l := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le
        (le_trans (Real.exp_one_lt_d9.le) (by norm_num)) l
    rw [div_le_iff₀ hf] at h1
    linarith [mul_le_mul_of_nonneg_right h2 hf.le]
  have hc0 : (0 : ℝ) ≤ (R.choose l : ℕ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (B.choose l : ℕ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (l : ℝ) ^ l := by positivity
  calc ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l)
      = ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * ((l : ℝ) ^ l * (l : ℝ) ^ l * (l : ℝ) ^ l) := by
        rw [show 3 * l = l + l + l by ring, pow_add, pow_add]
    _ ≤ ((R : ℝ) ^ l / l.factorial) * ((B : ℝ) ^ l / l.factorial) *
          ((3 ^ l * l.factorial) * (3 ^ l * l.factorial) * (l : ℝ) ^ l) := by
        gcongr
    _ = (9 * R * B * l : ℝ) ^ l := by
        field_simp
        rw [mul_pow, mul_pow, mul_pow, show (9 : ℝ) ^ l = 3 ^ l * 3 ^ l by
          rw [← mul_pow]; norm_num]
        ring
    _ ≤ ((3 / 10 : ℝ) * (B : ℝ) ^ 3) ^ l := by
        apply pow_le_pow_left₀ (by positivity)
        have hl' : (30 : ℝ) * R * l ≤ (B : ℝ) ^ 2 := by exact_mod_cast hl
        have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
        nlinarith
    _ = (3 / 10 : ℝ) ^ l * (B : ℝ) ^ (3 * l) := by
        rw [mul_pow, ← pow_mul, mul_comm 3 l]

/-- The assignments failing Hall's condition up to `h`. -/
noncomputable def badG (h : ℕ) : Finset (Fin R → Fin 3 → β) := by
  classical exact (univ : Finset (Fin R → Fin 3 → β)).filter fun nbr => ¬ HallTo h nbr

/-- **Few assignments fail** (proof of Lemma 9.3, the manuscript's union bound): if `30 R h ≤ B²`
for `B` intermediate positions, at most a fraction `9/70` of the assignments of three neighbours
fail Hall's condition for some set of at most `h` positions. -/
theorem card_badG_le (h : ℕ) [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2) :
    ((badG (R := R) (β := β) h).card : ℝ) ≤
      9 / 70 * (Fintype.card (Fin R → Fin 3 → β) : ℝ) := by
  classical
  set B := Fintype.card β with hBdef
  -- every failing assignment lies in one of the sets `inSet s T`
  have hcover : badG (R := R) (β := β) h ⊆ (Icc 2 h).biUnion fun l =>
      (powersetCard l (univ : Finset (Fin R))).biUnion fun s =>
        (powersetCard l (univ : Finset β)).biUnion fun T => inSet s T := by
    intro nbr hnbr
    have hcon : ¬ HallTo h nbr := by
      unfold badG at hnbr
      simpa using hnbr
    obtain ⟨s, hsh, hlt⟩ : ∃ s : Finset (Fin R), s.card ≤ h ∧ (nbhd nbr s).card < s.card := by
      simp only [HallTo, not_forall, not_le] at hcon
      obtain ⟨s, hs, hlt⟩ := hcon
      exact ⟨s, hs, hlt⟩
    have hl2 : 2 ≤ s.card := by
      by_contra h2
      push Not at h2
      interval_cases hsc : s.card
      · omega
      · obtain ⟨r, rfl⟩ := card_eq_one.1 hsc
        have : (nbhd nbr {r}).Nonempty := by
          simp only [nbhd, singleton_biUnion]
          exact ⟨nbr r 0, mem_image_of_mem _ (mem_univ _)⟩
        have := this.card_pos
        omega
    have hlR : s.card ≤ R := by
      have := card_le_univ s
      simpa using this
    have hlB : s.card ≤ B := by
      have h1 : s.card * s.card ≤ B * B := by
        have : s.card * s.card ≤ R * h := Nat.mul_le_mul hlR hsh
        nlinarith
      exact Nat.mul_self_le_mul_self_iff.1 h1
    obtain ⟨T, hNT, hT⟩ := exists_superset_card_eq (s := nbhd nbr s) hlt.le hlB
    simp only [mem_biUnion, mem_Icc, mem_powersetCard, subset_univ, true_and]
    refine ⟨s.card, ⟨hl2, hsh⟩, s, rfl, T, hT, ?_⟩
    simp only [inSet, Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · simp only [Fintype.mem_piFinset]
      intro i
      apply hNT
      simp only [nbhd, mem_biUnion, mem_image, mem_univ, true_and]
      exact ⟨r, hr, i, rfl⟩
    · exact mem_univ _
  -- count
  have hcard := card_le_card hcover
  have hle1 : ((Icc 2 h).biUnion fun l =>
      (powersetCard l (univ : Finset (Fin R))).biUnion fun s =>
        (powersetCard l (univ : Finset β)).biUnion fun T => inSet s T).card ≤
      ∑ l ∈ Icc 2 h, ∑ s ∈ powersetCard l (univ : Finset (Fin R)),
        ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card := by
    refine (card_biUnion_le).trans (sum_le_sum fun l _ => ?_)
    refine (card_biUnion_le).trans (sum_le_sum fun s _ => ?_)
    exact card_biUnion_le
  have hcount : ((badG (R := R) (β := β) h).card : ℝ) ≤
      ∑ l ∈ Icc 2 h, ((R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) : ℕ) : ℝ) := by
    have h1 := hcard.trans hle1
    have h2 : ∀ l ∈ Icc 2 h, ∑ s ∈ powersetCard l (univ : Finset (Fin R)),
        ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card =
          R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) := by
      intro l _
      have h3 : ∀ s ∈ powersetCard l (univ : Finset (Fin R)),
          ∑ T ∈ powersetCard l (univ : Finset β), (inSet s T).card =
            B.choose l * ((l ^ 3) ^ l * (B ^ 3) ^ (R - l)) := by
        intro s hs
        rw [mem_powersetCard] at hs
        rw [sum_congr rfl fun T hT => by
          rw [card_inSet, (mem_powersetCard.1 hT).2, hs.2]]
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]
      rw [sum_congr rfl h3, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    rw [sum_congr rfl h2] at h1
    exact_mod_cast h1
  have hB1 : 1 ≤ B := Fintype.card_pos
  have hBpos : (0 : ℝ) < (B : ℝ) ^ (3 * R) := by positivity
  have hall : ((univ : Finset (Fin R → Fin 3 → β)).card : ℝ) = (B : ℝ) ^ (3 * R) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  -- each term is at most `(3/10)^l B^{3R}`
  have hterm : ∀ l ∈ Icc 2 h, ((R.choose l * B.choose l * (l ^ 3) ^ l * (B ^ 3) ^ (R - l) : ℕ) : ℝ)
      ≤ (3 / 10 : ℝ) ^ l * (B : ℝ) ^ (3 * R) := by
    intro l hl
    rw [mem_Icc] at hl
    by_cases hlR : l ≤ R
    · have hlh : 30 * R * l ≤ B ^ 2 := le_trans (Nat.mul_le_mul_left _ hl.2) hB
      have ht := term_le B l hlh
      have e1 : (B : ℝ) ^ (3 * R) = (B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l)) := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [e1, ← pow_mul, ← pow_mul]
      have hB3 : (0 : ℝ) ≤ (B : ℝ) ^ (3 * (R - l)) := by positivity
      calc ((R.choose l : ℕ) : ℝ) * (B.choose l : ℕ) * (l : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l))
          ≤ (3 / 10 : ℝ) ^ l * (B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l)) :=
            mul_le_mul_of_nonneg_right ht hB3
        _ = (3 / 10 : ℝ) ^ l * ((B : ℝ) ^ (3 * l) * (B : ℝ) ^ (3 * (R - l))) := by ring
    · push Not at hlR
      rw [Nat.choose_eq_zero_of_lt hlR]
      simp only [zero_mul, Nat.cast_zero]
      positivity
  have hsum := (hcount.trans (sum_le_sum hterm))
  rw [← sum_mul] at hsum
  have hgeom : ∑ l ∈ Icc 2 h, (3 / 10 : ℝ) ^ l ≤ (3 / 10) ^ 2 / (1 - 3 / 10) := by
    have : Icc 2 h = Ico 2 (h + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
    rw [this]
    exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
  have hfin : ((badG (R := R) (β := β) h).card : ℝ) ≤ (3 / 10) ^ 2 / (1 - 3 / 10) * (B : ℝ) ^ (3 * R) :=
    hsum.trans (mul_le_mul_of_nonneg_right hgeom hBpos.le)
  have hc : (3 / 10 : ℝ) ^ 2 / (1 - 3 / 10) = 9 / 70 := by norm_num
  rw [hc] at hfin
  rw [← hall, card_univ] at hfin
  exact hfin

/-- **The routing graph exists** (proof of Lemma 9.3): if `30 R h ≤ B²` for `B` intermediate
positions, some assignment of three neighbours to every bank position satisfies Hall's condition
for every set of at most `h` positions. -/
theorem exists_hallGraph (h : ℕ) [Nonempty β] (hB : 30 * R * h ≤ Fintype.card β ^ 2) :
    ∃ nbr : Fin R → Fin 3 → β, HallTo h nbr := by
  classical
  have h1 := card_badG_le (R := R) (β := β) h hB
  by_contra hcon
  push Not at hcon
  have hb : badG (R := R) (β := β) h = univ := by
    unfold badG
    ext nbr
    simp [hcon nbr]
  rw [hb, card_univ] at h1
  have hpos : (0 : ℝ) < (Fintype.card (Fin R → Fin 3 → β) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  linarith

/-- An injection between two indexings extends to a permutation. -/
lemma exists_perm_extend {h : ℕ} (f g : Fin h → β) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ σ : Equiv.Perm β, ∀ j, σ (f j) = g j := by
  classical
  let e : {x // x ∈ Set.range f} ≃ {y // y ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨Equiv.extendSubtype e, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f j) ⟨j, rfl⟩]
  have : (Equiv.ofInjective f hf).symm ⟨f j, ⟨j, rfl⟩⟩ = j :=
    Equiv.ofInjective_symm_apply hf j
  simp only [e, Equiv.trans_apply, this, Equiv.ofInjective_apply]

/-- **Distinct neighbours from Hall's condition**: for every list `ℓ` of `h` distinct bank
positions there is one link `lk j` per destination with pairwise distinct neighbours
`nbr (ℓ j) (lk j)` (what bipartite matching finds). -/
theorem exists_sdr {h : ℕ} {nbr : Fin R → Fin 3 → β} (hn : HallTo h nbr) (ℓ : Fin h → Fin R)
    (hℓ : Function.Injective ℓ) :
    ∃ lk : Fin h → Fin 3, Function.Injective fun j => nbr (ℓ j) (lk j) := by
  classical
  have hall : ∀ s : Finset (Fin h), s.card ≤ (s.biUnion fun j => univ.image (nbr (ℓ j))).card := by
    intro s
    have h1 : s.biUnion (fun j => univ.image (nbr (ℓ j))) = nbhd nbr (s.image ℓ) := by
      rw [nbhd, image_biUnion]
    have h2 : (s.image ℓ).card = s.card := card_image_of_injective _ hℓ
    have h3 : s.card ≤ h := by simpa using card_le_univ s
    rw [h1, ← h2]
    exact hn _ (h2 ▸ h3)
  obtain ⟨μ, hμ, hμt⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hlk : ∀ j, ∃ i, nbr (ℓ j) i = μ j := by
    intro j
    have := hμt j
    simpa using this
  choose lk hlk using hlk
  refine ⟨lk, fun j j' hjj => hμ ?_⟩
  have e1 := hlk j
  have e2 := hlk j'
  simp only at hjj
  rw [← e1, ← e2]
  exact hjj

/-- **Hall assignment** for one list: for every list `ℓ` of `h` distinct bank positions and
injective source positions `src`, there are a permutation `σ` of the intermediate positions and a
link `lk j` for every destination such that link `lk j` of `ℓ j` is `σ (src j)`. -/
theorem exists_assign {h : ℕ} {nbr : Fin R → Fin 3 → β} (hn : HallTo h nbr) (src : Fin h → β)
    (hsrc : Function.Injective src) (ℓ : Fin h → Fin R) (hℓ : Function.Injective ℓ) :
    ∃ (σ : Equiv.Perm β) (lk : Fin h → Fin 3), ∀ j, nbr (ℓ j) (lk j) = σ (src j) := by
  classical
  have hall : ∀ s : Finset (Fin h), s.card ≤ (s.biUnion fun j => univ.image (nbr (ℓ j))).card := by
    intro s
    have h1 : s.biUnion (fun j => univ.image (nbr (ℓ j))) = nbhd nbr (s.image ℓ) := by
      rw [nbhd, image_biUnion]
    have h2 : (s.image ℓ).card = s.card := card_image_of_injective _ hℓ
    have h3 : s.card ≤ h := by simpa using card_le_univ s
    rw [h1, ← h2]
    exact hn _ (h2 ▸ h3)
  obtain ⟨μ, hμ, hμt⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hlk : ∀ j, ∃ i, nbr (ℓ j) i = μ j := by
    intro j
    have := hμt j
    simpa using this
  choose lk hlk using hlk
  obtain ⟨σ, hσ⟩ := exists_perm_extend src μ hsrc hμ
  exact ⟨σ, lk, fun j => (hlk j).trans (hσ j).symm⟩

end Bank

end Graded
