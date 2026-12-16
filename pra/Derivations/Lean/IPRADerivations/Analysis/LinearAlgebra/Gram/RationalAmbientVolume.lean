import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalModelVolume
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftGram

/-! # The chart contribution is the ambient discriminant

The hyperbolic pairs contribute a unit. Negating the final block
does not change the absolute determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalAbsoluteProduct (abs_split abs_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (blockDiagMat)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J C p h r G d : PTm n}

theorem ambient_volume (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d) :
    let D := scalarAbs (determinant (x.chart p h d r) d)
    Γ ⊢[PRAAx] rationalEq
      (multiply (multiply D D) (scalarAbs (determinant (blockDiagMat J C p h) (p+h))))
      (scalarAbs (determinant G d)) := by
  intro D
  have modelDet := model_volume (Γ := Γ) J C p h r
  ipra_rw [← dim] at gram using [subst_matEq,subst_metricGram]
  ipra_rw [← dim] at modelDet using [RationalArgmin.subst_rationalEq,
    GaussianRationalL1.subst_scalarAbs,subst_determinant]
  refine rationalEq_trans (rationalEq_multiply_congr (rationalEq_refl _)
    (rationalEq_symm modelDet)) ?_
  exact rationalEq_symm (abs_split (rationalEq_trans
    (rationalEq_symm (determinant_congr_matEq _ _ d gram))
    (disc_square (model J C p h r) _ d)))

#print axioms ambient_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
