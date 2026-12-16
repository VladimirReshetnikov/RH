import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale

/-! # Isometries preserve the absolute determinant of a chart

Taking determinants in the isometry relation gives a common nonzero
metric factor. Cancelling it leaves the square of the determinant equal
to one, without assuming positivity of the metric. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBorderScale (abs_natCode)
open RationalDivision (divide_multiply_right divide_rationalEq_congr divide_self multiply_one_right
  rationalEq_multiply_congr rationalEq_of_eq rationalEq_recode rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G F d : PTm n}

theorem unit_of_product_fixed {s g : PTm n} (nz : Γ ⊢[PRAAx] nonzero g)
    (fixed : Γ ⊢[PRAAx] rationalEq (multiply s g) g) :
    Γ ⊢[PRAAx] rationalEq s (natCode one) := by
  have unit := divide_self g nz
  have div := divide_rationalEq_congr nz fixed (rationalEq_refl g)
  have cancel := (divide_multiply_right (Γ := Γ) s g g).eqTrans
    ((multiply_congr (.eqRefl s) unit).eqTrans (multiply_one_right s))
  exact rationalEq_trans (rationalEq_symm (rationalEq_recode s))
    (rationalEq_of_eq (cancel.eqSymm.eqTrans (div.eqTrans unit)))

theorem isometry_volume (nz : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant F d)) (natCode one) := by
  have fixed := rationalEq_trans (rationalEq_symm (disc_square G F d))
    (determinant_congr_matEq _ _ d iso)
  have sq := unit_of_product_fixed nz fixed
  have one_sq := rationalEq_trans (rationalEq_of_eq (multiply_one_right (Γ := Γ) (natCode one)))
    (rationalEq_recode _)
  exact rationalEq_trans (abs_eq_of_square_eq (rationalEq_trans sq (rationalEq_symm one_sq)))
    (abs_natCode one)

theorem chart_isometry_volume (X : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant G d))
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (matMul X F d d d) d))
      (scalarAbs (determinant X d)) := by
  refine rationalEq_trans (abs_congr (determinant_matMul X F d)) (rationalEq_trans (abs_mul _ _) ?_)
  exact rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _) (isometry_volume nz iso))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _))

#print axioms isometry_volume
#print axioms chart_isometry_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph
