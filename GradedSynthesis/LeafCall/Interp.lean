import GradedSynthesis.LeafCall.Gates
import GradedSynthesis.Phys.Words
import GradedSynthesis.Phys.OpAlg

/-!
# Fed large-leaf calls IV: the controlled microleaf interpreter

* `isBlk_interp`: the microleaf interpreter `Micro.ipL` (`Micro/Interp.lean`), placed on the
  programme register and the scratch (temporaries) and the microleaf wires (persistent), is
  block diagonal in all other wires and acts on the microleaf wires by `Micro.Ym p s` (`p` the
  programme register, `s` the scratch); on a clean scratch this is the microleaf semantics
  `Micro.csemL p` (`Micro.Ym_clean`).
* `gCF`, `gCB`: the interpreter and its exact adjoint (reversed list of inverse gates),
  degenerate gates normalised (`S1.normL`), controlled by the flags `fw`, `bw` with the clean
  ancilla `cq` (`ctrlList`; a disabled call is exactly the identity).
* `listOp_gM_s₂` (**the middle block**): copy, controlled interpreter forward and backward,
  uncopy, applied to the loaded state `s₂`, act as the logical call operator `V`: on the
  selector value `ℓ` (caller label `y`, cell label `(k, g, p, r)`) the microleaf semantics of the
  programme `tabB y (p, r_intra)`, forward on grade one, as its adjoint on grade zero, enabled
  by `k`.
-/

open Matrix

set_option synthInstance.maxSize 2048

namespace Graded

namespace LeafCall

/-! ### Wires of normalised and adjoint gate lists -/

section WiresN

variable {ι : Type*} [DecidableEq ι]

lemma wires_normG (g : Gate ι) : ∀ g' ∈ S1.normG g, ∀ v ∈ g'.wires, v ∈ g.wires := by
  cases g with
  | cnot a b =>
    simp only [S1.normG]
    split_ifs with h
    · simp
    · simp
  | cz a b =>
    simp only [S1.normG]
    split_ifs with h
    · simp [Gate.wires]
    · simp
  | toffoli a b c =>
    simp only [S1.normG]
    split_ifs with h1 h2
    · simp
    · intro g' hg' v hv
      simp only [List.mem_singleton] at hg'
      subst hg'
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
      tauto
    · simp
  | _ => simp [S1.normG]

lemma wires_normL (gs : List (Gate ι)) :
    ∀ g ∈ S1.normL gs, ∀ v ∈ g.wires, ∃ g₀ ∈ gs, v ∈ g₀.wires := by
  intro g hg v hv
  simp only [S1.normL, List.mem_flatMap] at hg
  obtain ⟨g₀, hg₀, hg⟩ := hg
  exact ⟨g₀, hg₀, wires_normG g₀ g hg v hv⟩

end WiresN

namespace LCallB

variable (G : LCallB)

/-! ### The interpreter on the call's wires -/

/-- The microleaf interpreter. -/
noncomputable abbrev ip : List (Gate (Micro.IWm G.bexp G.m G.K)) := Micro.ipL G.bexp G.m G.K

/-- The interpreter on the call's wires. -/
noncomputable def gsI : List (Gate G.Wire) := G.ip.map (Gate.map G.ιI)
/-- The interpreter, degenerate gates normalised. -/
noncomputable def gsF : List (Gate G.Wire) := S1.normL G.gsI
/-- The exact adjoint of the interpreter, degenerate gates normalised. -/
noncomputable def gsB : List (Gate G.Wire) := S1.normL (S1.adjL G.gsI)
/-- The interpreter controlled by the forward flag. -/
noncomputable def gCF : List (Gate G.Wire) := ctrlList G.fwW G.cqW G.gsF
/-- The adjoint interpreter controlled by the backward flag. -/
noncomputable def gCB : List (Gate G.Wire) := ctrlList G.bwW G.cqW G.gsB
/-- **The middle block**: copy, controlled interpreter forward and backward, uncopy. -/
noncomputable def gM : List (Gate G.Wire) := G.gCp ++ G.gCF ++ G.gCB ++ G.gCp.reverse

/-- **The logical operator of one call**: on the selector value `ℓ`, the microleaf semantics of
the selected programme, forward on grade one and as its adjoint on grade zero, enabled by `k`. -/
noncomputable def V : Op G.Pers :=
  selOpG fun ℓ : Bits G.Sel =>
    execOp (Micro.csemL G.bexp G.m G.K (G.pcode ℓ)) (!G.grV ℓ) (G.enV ℓ)

/-- The interpreter at a value of the temporaries (programme register and scratch). -/
noncomputable abbrev Yi (t : Bits G.Tmp) : Op G.Q :=
  Micro.Ym (bexp := G.bexp) (m := G.m) (t ∘ LTB.prog) (t ∘ LTB.scr)

lemma ιI_inl (z : Bits G.Wire) : (z ∘ G.ιI) ∘ Sum.inl = (z ∘ Sum.inr) ∘ LTB.prog := rfl

lemma ιI_inrr (z : Bits G.Wire) :
    (z ∘ G.ιI) ∘ Sum.inr ∘ Sum.inr = (z ∘ Sum.inr) ∘ LTB.scr := rfl

lemma not_mem_range_ιI {v : G.Wire} (hv : ∀ q, v ≠ Sum.inl (Sum.inr q))
    (hp : ∀ j, v ≠ Sum.inr (.prog j)) (hs : ∀ s, v ≠ Sum.inr (.scr s)) : ¬∃ x, G.ιI x = v := by
  rintro ⟨x, rfl⟩
  rcases x with j | q | s
  · exact hp j rfl
  · exact hv q rfl
  · exact hs s rfl

lemma agreeOff_ιI_iff (z z' : Bits G.Wire) :
    (AgreeOff G.ιI z z' ∧ (z ∘ G.ιI) ∘ Sum.inl = (z' ∘ G.ιI) ∘ Sum.inl ∧
        (z ∘ G.ιI) ∘ Sum.inr ∘ Sum.inr = (z' ∘ G.ιI) ∘ Sum.inr ∘ Sum.inr) ↔
      (z ∘ Sum.inr = z' ∘ Sum.inr ∧ z ∘ Sum.inl ∘ Sum.inl = z' ∘ Sum.inl ∘ Sum.inl) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨funext fun t => ?_, funext fun l => ?_⟩
    · cases t with
      | prog j => exact congrFun h2 j
      | scr s => exact congrFun h3 s
      | _ =>
        apply h1
        exact G.not_mem_range_ιI (fun q h => by cases h) (fun j h => by cases h)
          (fun s h => by cases h)
    · apply h1
      exact G.not_mem_range_ιI (fun q h => by cases h) (fun j h => by cases h)
        (fun s h => by cases h)
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, ?_, ?_⟩
    · rcases v with (l | q) | t
      · exact congrFun h2 l
      · exact absurd ⟨.inr (.inl q), rfl⟩ hv
      · exact congrFun h1 t
    · rw [G.ιI_inl, G.ιI_inl, h1]
    · rw [G.ιI_inrr, G.ιI_inrr, h1]

/-- **The interpreter is block diagonal**, acting by `Ym` of the programme register and the
scratch. -/
theorem isBlk_interp : IsBlk (liftOp G.ιI (Circ.listOp G.ip)) G.Yi := by
  intro z z'
  rw [liftOp_apply G.ιI_injective, Micro.listOp_ipL_apply]
  by_cases hc : z ∘ Sum.inr = z' ∘ Sum.inr ∧ z ∘ Sum.inl ∘ Sum.inl = z' ∘ Sum.inl ∘ Sum.inl
  · have h := (G.agreeOff_ιI_iff z z').2 hc
    rw [if_pos h.1, if_pos h.2, if_pos hc]
    rfl
  · rw [if_neg hc]
    by_cases h1 : AgreeOff G.ιI z z'
    · rw [if_pos h1, if_neg]
      intro h2
      exact hc ((G.agreeOff_ιI_iff z z').1 ⟨h1, h2⟩)
    · rw [if_neg h1]

/-! ### Controlled interpreter -/

lemma ιI_ne (x : Micro.IWm G.bexp G.m G.K) :
    G.ιI x ≠ G.fwW ∧ G.ιI x ≠ G.bwW ∧ G.ιI x ≠ G.cqW := by
  rcases x with j | q | s <;> simp [ιI, fwW, bwW, cqW, tW]

lemma wires_gsI : ∀ g ∈ G.gsI, ∀ v ∈ g.wires, ∃ x, G.ιI x = v := by
  intro g hg v hv
  simp only [gsI, List.mem_map] at hg
  obtain ⟨g₀, -, rfl⟩ := hg
  rw [Gate.wires_map, List.mem_map] at hv
  obtain ⟨x, -, rfl⟩ := hv
  exact ⟨x, rfl⟩

lemma wires_gsF : ∀ g ∈ G.gsF, ∀ v ∈ g.wires, ∃ x, G.ιI x = v := by
  intro g hg v hv
  obtain ⟨g₀, hg₀, hv₀⟩ := wires_normL _ g hg v hv
  exact G.wires_gsI g₀ hg₀ v hv₀

lemma wires_gsB : ∀ g ∈ G.gsB, ∀ v ∈ g.wires, ∃ x, G.ιI x = v := by
  intro g hg v hv
  obtain ⟨g₀, hg₀, hv₀⟩ := wires_normL _ g hg v hv
  simp only [S1.adjL, List.mem_map, List.mem_reverse] at hg₀
  obtain ⟨g₁, hg₁, rfl⟩ := hg₀
  rw [S1.wires_adjG] at hv₀
  exact G.wires_gsI g₁ hg₁ v hv₀

lemma listOp_gsF : Circ.listOp G.gsF = liftOp G.ιI (Circ.listOp G.ip) := by
  rw [gsF, S1.listOp_normL, gsI, Circ.listOp_map G.ιI_injective]

lemma listOp_gsB : Circ.listOp G.gsB = (liftOp G.ιI (Circ.listOp G.ip))ᴴ := by
  rw [gsB, S1.listOp_normL, S1.listOp_adjL, gsI, Circ.listOp_map G.ιI_injective]

lemma proj_cq_s₃ :
    (Circ.proj G.cqW false * bemb G.s₃ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₃ := by
  unfold Circ.proj
  rw [mono_id_mul_bemb]
  have : ((fun x : Bits G.Wire => if x G.cqW = false then (1 : ℂ) else 0) ∘ G.s₃) =
      fun _ => 1 := by
    funext s
    simp only [Function.comp_apply]
    rw [if_pos]
    rfl
  rw [this, mono_id_one, Matrix.mul_one]

/-- **The forward-controlled interpreter on `s₃`.** -/
theorem listOp_gCF_s₃ :
    (Circ.listOp G.gCF * bemb G.s₃ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) =
      bemb G.s₃ * selOpG (fun ℓ => if G.τ₃ ℓ .fw then G.Yi (G.τ₃ ℓ) else 1) := by
  have hc : ∀ g ∈ G.gsF, G.fwW ∉ g.wires := fun g hg hv => by
    obtain ⟨x, hx⟩ := G.wires_gsF g hg _ hv
    exact (G.ιI_ne x).1 hx
  have hq : ∀ g ∈ G.gsF, G.cqW ∉ g.wires := fun g hg hv => by
    obtain ⟨x, hx⟩ := G.wires_gsF g hg _ hv
    exact (G.ιI_ne x).2.2 hx
  have hcq : G.fwW ≠ G.cqW := G.ne_of_wcls (by simp)
  rw [← G.proj_cq_s₃, ← Matrix.mul_assoc, gCF, listOp_ctrlList _ hc hq (fun g hg => by
      exact S1.nodup_normL _ g hg) hcq, Matrix.mul_assoc, G.proj_cq_s₃, G.listOp_gsF]
  exact (G.isBlk_interp.ctrlOp LTB.fw).mul_bemb G.τ₃

/-- **The backward-controlled adjoint interpreter on `s₃`.** -/
theorem listOp_gCB_s₃ :
    (Circ.listOp G.gCB * bemb G.s₃ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) =
      bemb G.s₃ * selOpG (fun ℓ => if G.τ₃ ℓ .bw then (G.Yi (G.τ₃ ℓ))ᴴ else 1) := by
  have hc : ∀ g ∈ G.gsB, G.bwW ∉ g.wires := fun g hg hv => by
    obtain ⟨x, hx⟩ := G.wires_gsB g hg _ hv
    exact (G.ιI_ne x).2.1 hx
  have hq : ∀ g ∈ G.gsB, G.cqW ∉ g.wires := fun g hg hv => by
    obtain ⟨x, hx⟩ := G.wires_gsB g hg _ hv
    exact (G.ιI_ne x).2.2 hx
  have hcq : G.bwW ≠ G.cqW := G.ne_of_wcls (by simp)
  rw [← G.proj_cq_s₃, ← Matrix.mul_assoc, gCB, listOp_ctrlList _ hc hq (fun g hg => by
      exact S1.nodup_normL _ g hg) hcq, Matrix.mul_assoc, G.proj_cq_s₃, G.listOp_gsB]
  exact (G.isBlk_interp.conjTranspose.ctrlOp LTB.bw).mul_bemb G.τ₃

/-- On the copied state the interpreter acts by the microleaf semantics of the programme. -/
lemma Yi_τ₃ (ℓ : Bits G.Sel) : G.Yi (G.τ₃ ℓ) = Micro.csemL G.bexp G.m G.K (G.pcode ℓ) := by
  show Micro.Ym (G.τ₃ ℓ ∘ LTB.prog) (G.τ₃ ℓ ∘ LTB.scr) = _
  rw [G.τ₃_prog, G.τ₃_scr, Micro.Ym_clean]

/-- The two controlled blocks compose to the executed operator. -/
lemma sel_exec (ℓ : Bits G.Sel) :
    (if G.τ₃ ℓ .bw then (G.Yi (G.τ₃ ℓ))ᴴ else 1) * (if G.τ₃ ℓ .fw then G.Yi (G.τ₃ ℓ) else 1) =
      execOp (Micro.csemL G.bexp G.m G.K (G.pcode ℓ)) (!G.grV ℓ) (G.enV ℓ) := by
  rw [G.τ₃_fw, G.τ₃_bw, G.Yi_τ₃]
  unfold execOp
  cases G.enV ℓ <;> cases G.grV ℓ <;> simp

/-- **The middle block on the loaded state.** -/
theorem listOp_gM_s₂ :
    (Circ.listOp G.gM * bemb G.s₂ : Matrix (Bits G.Wire) (Bits G.Pers) ℂ) = bemb G.s₂ * G.V := by
  have hM : Circ.listOp G.gM = Circ.listOp G.gCp.reverse * (Circ.listOp G.gCB *
      (Circ.listOp G.gCF * Circ.listOp G.gCp)) := by
    simp only [gM, Circ.listOp_append]
  rw [hM]
  simp only [Matrix.mul_assoc]
  rw [G.listOp_gCp_s₂, G.listOp_gCF_s₃, ← Matrix.mul_assoc (Circ.listOp G.gCB), G.listOp_gCB_s₃,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, G.listOp_gCp_rev_s₃, Matrix.mul_assoc, selOpG_mul]
  congr 1
  unfold V
  congr 1
  funext ℓ
  exact G.sel_exec ℓ

end LCallB

end LeafCall

end Graded
