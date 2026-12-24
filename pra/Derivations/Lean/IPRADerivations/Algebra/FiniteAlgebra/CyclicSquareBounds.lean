import IPRADerivations.Algebra.FiniteAlgebra.CyclicPositiveSquares
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoSidedBound

/-! # Two-sided bounds from cyclic adjoint squares

If M + L and M − L are adjoint squares, their constant coefficients
are nonnegative. These two inequalities bound L at zero on both sides. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalAlgebra (add_congr minusOne negative_minus_multiply)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (add negative)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d M L : PTm n} {hd : Γ ⊢[PRAAx] le two d}

theorem IsSquare.add_nonnegative (h : IsSquare hd (ofVector Γ d M + ofVector Γ d L)) :
    Γ ⊢[PRAAx] rationalLE scalarZero (add (entry M zero) (entry L zero)) :=
  rationalLE_congr (.eqRefl _) (rational_add_at d M L zero (le_trans Common.one_le_two hd))
    (h.nonnegative_of_eq (of_add Γ d M L))

theorem IsSquare.sub_nonnegative (h : IsSquare hd (ofVector Γ d M - ofVector Γ d L)) :
    Γ ⊢[PRAAx] rationalLE scalarZero (add (entry M zero) (negative (entry L zero))) := by
  have k : IsSquare hd (ofVector Γ d M + ofVector Γ d (rationalScale d minusOne L)) := by
    rw [of_neg, ← _root_.sub_eq_add_neg]
    exact h
  have e := (rational_scale_at d minusOne L zero (le_trans Common.one_le_two hd)).eqTrans
    (negative_minus_multiply (entry L zero)).eqSymm
  exact rationalLE_congr (.eqRefl _) (add_congr (.eqRefl _) e) k.add_nonnegative

theorem bounds_of_squares (plus : IsSquare hd (ofVector Γ d M + ofVector Γ d L))
    (minus : IsSquare hd (ofVector Γ d M - ofVector Γ d L)) :
    Γ ⊢[PRAAx] rationalLE (negative (entry M zero)) (entry L zero) ⋏
      rationalLE (entry L zero) (entry M zero) :=
  RationalOrderLaws.bounds_of_sums plus.add_nonnegative minus.sub_nonnegative

#print axioms IsSquare.add_nonnegative
#print axioms IsSquare.sub_nonnegative
#print axioms bounds_of_squares

end LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing
