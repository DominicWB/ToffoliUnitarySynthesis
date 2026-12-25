import GradedSynthesis.Phys.CallBank

/-!
# Temporary wires of the child-call gadgets

* `BankTW`: wires of one parent bank event: the parent resource (reference `pR`, output `pO`),
  the correction-load wire `pt` of the parent teleportation, the one-hot indicators `te` of the
  high part and `tz` of the low part of the label read by the parent teleportation (and by the
  triple decoder), the scratch `sc` of their split loads, the one-hot indicators `ey` of the
  slot label, the
  one-hot alternative (or group) indicators `ind` of the bank, and the bank scratch (tile ports,
  endpoint registers (unused by the routing), banks, shared routing ancillas).
* `XW`: extra wires of the coded gadget: the copy `ycp` of the slot label (the decoder's
  selection label), the encoded resources `rr`, `ro` (reference and output halves) of every
  child triple and code position, and the decoder's feed registers, routing flags and load wire.
* `WC`: wire classes; registers of different classes are disjoint.

Both types come with an explicit cardinality.
-/

namespace Graded

namespace Call

/-- Wire classes of the child-call gadgets. -/
inductive WC : Type
  | pers | tc | pR | pO | pt | te | tz | sc | ey | ind | bk | ycp | rr | ro | dec
  deriving DecidableEq

/-- Temporary wires of one parent bank event. -/
inductive BankTW (Lz Lt Ly R qt h K ng Mb : ℕ) : Type
  | pR : Fin (R * qt + R * qt) → BankTW Lz Lt Ly R qt h K ng Mb
  | pO : Fin (R * qt + R * qt) → BankTW Lz Lt Ly R qt h K ng Mb
  | pt : BankTW Lz Lt Ly R qt h K ng Mb
  | te : Bits (Fin Lt) → BankTW Lz Lt Ly R qt h K ng Mb
  | tz : Bits (Fin Lz) → BankTW Lz Lt Ly R qt h K ng Mb
  | sc : BankTW Lz Lt Ly R qt h K ng Mb
  | ey : Bits (Fin Ly) → BankTW Lz Lt Ly R qt h K ng Mb
  | ind : Fin Mb → BankTW Lz Lt Ly R qt h K ng Mb
  | tA : Fin h → Fin qt → BankTW Lz Lt Ly R qt h K ng Mb
  | tB : Fin h → Fin qt → BankTW Lz Lt Ly R qt h K ng Mb
  | iL : Fin h → Fin K → BankTW Lz Lt Ly R qt h K ng Mb
  | iR : Fin h → Fin K → BankTW Lz Lt Ly R qt h K ng Mb
  | bL : Fin R → Fin qt → BankTW Lz Lt Ly R qt h K ng Mb
  | bR : Fin R → Fin qt → BankTW Lz Lt Ly R qt h K ng Mb
  | anc : Fin ng → BankTW Lz Lt Ly R qt h K ng Mb
  deriving DecidableEq, Fintype

namespace BankTW

variable {Lz Lt Ly R qt h K ng Mb : ℕ}

/-- The class of a bank-event wire. -/
def cls : BankTW Lz Lt Ly R qt h K ng Mb → WC
  | pR _ => .pR
  | pO _ => .pO
  | pt => .pt
  | te _ => .te
  | tz _ => .tz
  | sc => .sc
  | ey _ => .ey
  | ind _ => .ind
  | tA _ _ => .bk
  | tB _ _ => .bk
  | iL _ _ => .bk
  | iR _ _ => .bk
  | bL _ _ => .bk
  | bR _ _ => .bk
  | anc _ => .bk

/-- The bank-event wires as a sum type. -/
def equivSum (Lz Lt Ly R qt h K ng Mb : ℕ) : BankTW Lz Lt Ly R qt h K ng Mb ≃
    (((Fin (R * qt + R * qt) ⊕ Fin (R * qt + R * qt)) ⊕ Unit) ⊕ (Bits (Fin Lz) ⊕ Unit)) ⊕
      ((Bits (Fin Lt) ⊕ Bits (Fin Ly)) ⊕ Fin Mb) ⊕
      (((Fin h × Fin qt) ⊕ (Fin h × Fin qt)) ⊕ ((Fin h × Fin K) ⊕ (Fin h × Fin K))) ⊕
      (((Fin R × Fin qt) ⊕ (Fin R × Fin qt)) ⊕ Fin ng) where
  toFun
    | pR i => .inl (.inl (.inl (.inl i)))
    | pO i => .inl (.inl (.inl (.inr i)))
    | pt => .inl (.inl (.inr ()))
    | tz a => .inl (.inr (.inl a))
    | sc => .inl (.inr (.inr ()))
    | te a => .inr (.inl (.inl (.inl a)))
    | ey a => .inr (.inl (.inl (.inr a)))
    | ind a => .inr (.inl (.inr a))
    | tA t i => .inr (.inr (.inl (.inl (.inl (t, i)))))
    | tB t i => .inr (.inr (.inl (.inl (.inr (t, i)))))
    | iL t k => .inr (.inr (.inl (.inr (.inl (t, k)))))
    | iR t k => .inr (.inr (.inl (.inr (.inr (t, k)))))
    | bL r i => .inr (.inr (.inr (.inl (.inl (r, i)))))
    | bR r i => .inr (.inr (.inr (.inl (.inr (r, i)))))
    | anc g => .inr (.inr (.inr (.inr g)))
  invFun
    | .inl (.inl (.inl (.inl i))) => pR i
    | .inl (.inl (.inl (.inr i))) => pO i
    | .inl (.inl (.inr ())) => pt
    | .inl (.inr (.inl a)) => tz a
    | .inl (.inr (.inr ())) => sc
    | .inr (.inl (.inl (.inl a))) => te a
    | .inr (.inl (.inl (.inr a))) => ey a
    | .inr (.inl (.inr a)) => ind a
    | .inr (.inr (.inl (.inl (.inl (t, i))))) => tA t i
    | .inr (.inr (.inl (.inl (.inr (t, i))))) => tB t i
    | .inr (.inr (.inl (.inr (.inl (t, k))))) => iL t k
    | .inr (.inr (.inl (.inr (.inr (t, k))))) => iR t k
    | .inr (.inr (.inr (.inl (.inl (r, i))))) => bL r i
    | .inr (.inr (.inr (.inl (.inr (r, i))))) => bR r i
    | .inr (.inr (.inr (.inr g))) => anc g
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (((i | i) | ⟨⟩) | (a | ⟨⟩)) | ((a | a) | a) |
      ((⟨t, i⟩ | ⟨t, i⟩) | (⟨t, k⟩ | ⟨t, k⟩)) | ((⟨r, i⟩ | ⟨r, i⟩) | g) <;> rfl

lemma card_eq : Fintype.card (BankTW Lz Lt Ly R qt h K ng Mb) =
    6 * (R * qt) + 2 + 2 ^ Lz + 2 ^ Lt + 2 ^ Ly + Mb + 2 * (h * qt) + 2 * (h * K) + ng := by
  rw [Fintype.card_congr (equivSum Lz Lt Ly R qt h K ng Mb)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_unit]
  ring

end BankTW

/-- Extra temporary wires of the coded gadget. -/
inductive XW (Ly q T : ℕ) (tw : Fin T → ℕ) : Type
  | ycp : Fin Ly → XW Ly q T tw
  | rr : (c : Fin T) → Parity.Enc q → Fin (tw c + tw c) → XW Ly q T tw
  | ro : (c : Fin T) → Parity.Enc q → Fin (tw c + tw c) → XW Ly q T tw
  | feed : (c : Fin T) → Fin (tw c + tw c) → XW Ly q T tw
  | flag : Fin 3 → XW Ly q T tw
  | ld : XW Ly q T tw
  deriving DecidableEq, Fintype

namespace XW

variable {Ly q T : ℕ} {tw : Fin T → ℕ}

/-- The class of an extra wire. -/
def cls : XW Ly q T tw → WC
  | ycp _ => .ycp
  | rr _ _ _ => .rr
  | ro _ _ _ => .ro
  | feed _ _ => .dec
  | flag _ => .dec
  | ld => .dec

/-- The extra wires as a sum type. -/
def equivSum (Ly q T : ℕ) (tw : Fin T → ℕ) : XW Ly q T tw ≃
    Fin Ly ⊕ (((Σ c, Parity.Enc q × Fin (tw c + tw c)) ⊕ (Σ c, Parity.Enc q × Fin (tw c + tw c))) ⊕
      ((Σ c, Fin (tw c + tw c)) ⊕ (Fin 3 ⊕ Unit))) where
  toFun
    | ycp i => .inl i
    | rr c k i => .inr (.inl (.inl ⟨c, k, i⟩))
    | ro c k i => .inr (.inl (.inr ⟨c, k, i⟩))
    | feed c i => .inr (.inr (.inl ⟨c, i⟩))
    | flag d => .inr (.inr (.inr (.inl d)))
    | ld => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl i => ycp i
    | .inr (.inl (.inl ⟨c, k, i⟩)) => rr c k i
    | .inr (.inl (.inr ⟨c, k, i⟩)) => ro c k i
    | .inr (.inr (.inl ⟨c, i⟩)) => feed c i
    | .inr (.inr (.inr (.inl d))) => flag d
    | .inr (.inr (.inr (.inr ()))) => ld
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | ((⟨c, k, i⟩ | ⟨c, k, i⟩) | (⟨c, i⟩ | d | ⟨⟩)) <;> rfl

lemma card_eq : Fintype.card (XW Ly q T tw) =
    Ly + (4 * (q * q + 2 * q) + 2) * ∑ c, tw c + 4 := by
  rw [Fintype.card_congr (equivSum Ly q T tw)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_unit]
  rw [Finset.mul_sum]
  have h1 : ∀ c, (q * q + (q + q)) * (tw c + tw c) = 2 * ((q * q + 2 * q) * tw c) := by
    intro c; ring
  simp only [h1, ← Finset.mul_sum]
  have h2 : ∑ c, (tw c + tw c) = 2 * ∑ c, tw c := by
    rw [Finset.mul_sum]; congr 1; funext c; ring
  rw [h2]
  ring_nf

end XW

end Call

end Graded
