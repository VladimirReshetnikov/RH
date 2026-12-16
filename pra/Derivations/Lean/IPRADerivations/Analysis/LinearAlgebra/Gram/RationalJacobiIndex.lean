import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiIdentity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds

/-! # Clearing the common border factor in Jacobi's identity

The pairing determinant has absolute value i times the border factor.
The bordered minor contributes d² times that factor and the ambient
Gram determinant contributes one more copy. Cancelling their square
leaves an estimate at every index t bounded by i. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr abs_mul abs_split)
open RationalArgmin (rationalEq denominator_positive)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr
  rationalEq_of_eq)
open RationalSplitFractions (split_eq)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {g y s h v d i t w : PTm n}

private theorem clear {a b : PTm n}
    (hw : Γ ⊢[PRAAx] le one w) (ht : Γ ⊢[PRAAx] le t i)
    (eq : Γ ⊢[PRAAx] (pw d two*w*w)*(one*one*b) ≐ i*w*(i*w)*a*one) :
    Γ ⊢[PRAAx] le (pw t two*a) (pw d two*b) := by
  refine le_trans (mul_le_mul_right a (pw_le_pw two ht)) ?_
  apply Common.mul_cancel_le (pw_one_le hw two)
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (le_congr (.eqRefl _) eq.eqSymm (le_refl _))

theorem index_bound
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (multiply s s) y) (multiply g h))
    (hs : Γ ⊢[PRAAx] rationalEq (scalarAbs s) (natCode (i*w)))
    (hg : Γ ⊢[PRAAx] rationalEq (scalarAbs g) (natCode (pw d two*w)))
    (hh : Γ ⊢[PRAAx] rationalEq (scalarAbs h) (natCode w))
    (hy : Γ ⊢[PRAAx] rationalEq y v)
    (hw : Γ ⊢[PRAAx] le one w) (ht : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] le (pw t two*magnitude v) (pw d two*denominatorOf v) := by
  have split := abs_split (rationalEq_symm eq)
  have bound := rationalEq_trans (abs_mul g h)
    (rationalEq_trans (rationalEq_multiply_congr hg hh)
      (rationalEq_of_eq (natCode_multiply _ _)))
  exact clear hw ht (split_eq (le_refl one) (le_refl one) (denominator_positive v)
    (le_refl one) split hs hs (abs_congr hy) bound)

#print axioms index_bound

end LeanProofs.IPRA.Analysis.RationalJacobi
