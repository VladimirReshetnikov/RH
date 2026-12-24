import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedTranspose
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEvenRow
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedProducts

/-! # Reading one pair of a signed product -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalSignedTranspose

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (add_congr multiply_congr multiply_negative multiply_commutative negative_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (subtract rationalEq_of_eq rationalEq_trans rationalEq_add_zero_right
  rationalEq_multiply_one_left multiply_zero_left)
open RationalMatrixAlgebra (pairTerm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b d i : PTm n}

theorem selector_pair (X j : PTm n) (he : Γ ⊢[PRAAx] lt (b*two+zero) d)
    (ho : Γ ⊢[PRAAx] lt (b*two+one) d) :
    Γ ⊢[PRAAx] rationalEq (pairTerm (evenRow d) X zero j b) (cell X (b*two+zero) j) := by
  refine rationalEq_trans (rationalEq_of_eq ?_)
    (rationalEq_trans (rationalEq_add_zero_right _) (rationalEq_multiply_one_left _))
  exact add_congr (multiply_congr (even_at he) (.eqRefl _))
    ((multiply_congr (odd_at ho) (.eqRefl _)).eqTrans (multiply_zero_left _))

theorem dual_pair (G j : PTm n) (hi : Γ ⊢[PRAAx] lt i d)
    (he : Γ ⊢[PRAAx] lt (b*two+zero) d) (ho : Γ ⊢[PRAAx] lt (b*two+one) d) :
    Γ ⊢[PRAAx] pairTerm (dual G d) G i j b ≐
      subtract (multiply (cell G (b*two+zero) i) (cell G (b*two+zero) j))
        (multiply (cell G (b*two+one) i) (cell G (b*two+one) j)) := by
  refine add_congr (multiply_congr (dual_even G hi he) (.eqRefl _))
    ((multiply_congr (dual_odd G hi ho) (.eqRefl _)).eqTrans ?_)
  exact (multiply_commutative _ _).eqTrans ((multiply_negative _ _).eqTrans
    (negative_congr (multiply_commutative _ _)))

#print axioms selector_pair
#print axioms dual_pair

end LeanProofs.IPRA.Analysis.RationalSignedTranspose
