import IPRADerivations.Algebra.FiniteAlgebra.CyclicBinomialProduct
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRing

/-! # Reading cyclic ring equalities at a chosen coordinate

A product is canonical even when its factors have raw rational
entries. This lets ring identities recover the scalar codes in the
current iPRA context. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry_congr)
open CyclicBinomial (coord)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d c A B X Y : PTm n}

theorem coord_eq (hc : Γ ⊢[PRAAx] lt c d)
    (h : ofVector Γ d A * ofVector Γ d X = ofVector Γ d B * ofVector Γ d Y) :
    Γ ⊢[PRAAx] coord d A X c ≐ coord d B Y c :=
  ipra_chain [← rational_product_at (cyclicTensor d) d A X c hc,
    entry_congr (product_eq Γ d h) (.eqRefl c), rational_product_at _ _ _ _ _ hc]

theorem coord_right (A : PTm n) (hc : Γ ⊢[PRAAx] lt c d)
    (h : ofVector Γ d X = ofVector Γ d Y) :
    Γ ⊢[PRAAx] coord d A X c ≐ coord d A Y c :=
  coord_eq hc (congrArg (ofVector Γ d A * ·) h)

theorem coord_move (A X Y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] coord d A (times d X Y) c ≐ coord d (times d A Y) X c := by
  refine coord_eq hc ?_
  rw [of_times,of_times,_root_.mul_comm (ofVector Γ d X),_root_.mul_assoc]

theorem coord_swap (A X Y : PTm n) (hc : Γ ⊢[PRAAx] lt c d) :
    Γ ⊢[PRAAx] coord d (times d A X) Y c ≐ coord d (times d A Y) X c :=
  coord_eq hc (_root_.mul_right_comm (ofVector Γ d A) (ofVector Γ d X) (ofVector Γ d Y))

#print axioms coord_eq
#print axioms coord_right
#print axioms coord_move
#print axioms coord_swap

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
