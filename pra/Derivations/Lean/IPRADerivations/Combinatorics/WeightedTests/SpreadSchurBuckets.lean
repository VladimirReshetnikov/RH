import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurDigits

/-! # Coordinate separation by frame codes

Two coordinates with a common quotient lie in the same half-open
interval. Reading the digits applies this estimate in every direction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C : PTm 2} {N c e radix δ i i' j : PTm n}

theorem bucket_close {x y : PTm n} (hδ : Γ ⊢[PRAAx] le one δ)
    (eq : Γ ⊢[PRAAx] quo x δ ≐ quo y δ) :
    Γ ⊢[PRAAx] lt x (y+δ) := by
  have pos := Common.pos_of_one_le hδ
  have next := (congrMul (.eqRefl δ) (congrSucc eq)).eqTrans (mul_succ _ _)
  exact lt_of_lt_of_le (lt_congr (.eqRefl _) next (Division.lt_mul_succ_quo pos))
    (add_le_add_right δ (Division.mul_quo_le pos))

theorem frame_close (hδ : Γ ⊢[PRAAx] le one δ) (h : Γ ⊢[PRAAx] inside C N c e radix δ)
    (hi : Γ ⊢[PRAAx] lt i N) (hi' : Γ ⊢[PRAAx] lt i' N)
    (eq : Γ ⊢[PRAAx] inst2 (frameCode C) i (data c e radix δ) ≐
      inst2 (frameCode C) i' (data c e radix δ))
    (hj : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] lt (inst2 C j (pairT i c)) (inst2 C j (pairT i' c)+δ) := by
  apply bucket_close hδ
  refine (frame_digit hδ h hi hj).eqSymm.eqTrans (Prf.eqTrans ?_ (frame_digit hδ h hi' hj))
  exact congrAp2 remF (congrAp2 quoF eq (.eqRefl _)) (.eqRefl _)

theorem frame_close_all (hδ : Γ ⊢[PRAAx] le one δ) (h : Γ ⊢[PRAAx] inside C N c e radix δ)
    (hi : Γ ⊢[PRAAx] lt i N) (hi' : Γ ⊢[PRAAx] lt i' N)
    (eq : Γ ⊢[PRAAx] inst2 (frameCode C) i (data c e radix δ) ≐
      inst2 (frameCode C) i' (data c e radix δ)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift e) ⟶
      lt (inst2 C (var 0) (pairT (Syn.shift i) (Syn.shift c)))
        (inst2 C (var 0) (pairT (Syn.shift i') (Syn.shift c))+Syn.shift δ)) := by
  ipra_enter [hj] with [hδ,h,hi,hi',eq] using [subst_inside,subst_data,subst_inst2]
  exact frame_close hδ h hi hi' eq hj

#print axioms bucket_close
#print axioms frame_close
#print axioms frame_close_all

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
