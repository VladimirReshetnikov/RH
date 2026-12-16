import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Taking the Gram matrix as the source metric

The adjoint of a rectangular map is then a left inverse.
Every isometric translate has the same Gram matrix and the same
energy trace, including for nonstandard input dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjoint_gram (G H A m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G H A m s) A s m s)
      (matMul (ratInv H s) (metricGram G A m s) s s s) s s := by
  let X := transpose A m s
  let B := ratInv H s
  refine matEq_trans (matMul_assoc _ G A s m m s) ?_
  exact matEq_trans (matMul_assoc B X _ s s m s)
    (matMul_congr_right B s s s (matEq_symm (matMul_assoc X G A s m m s)))

theorem induced_left_inverse (G H A m s : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H s))
    (gram : Γ ⊢[PRAAx] matEq (metricGram G A m s) H s s) :
    Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G H A m s) A s m s) (identityMat s) s s :=
  matEq_trans (adjoint_gram G H A m s)
    (matEq_trans (matMul_congr_right _ _ _ _ gram) (ratInv_mul_left H s nz))

theorem translate_gram (G U A m s : PTm n) (iso : Γ ⊢[PRAAx] isMetricIsometry G U m) :
    Γ ⊢[PRAAx] matEq (metricGram G (matMul U A m m s) m s) (metricGram G A m s) s s :=
  matEq_trans (gram_product G U A m m s)
    (matMul_congr_left A s m s (matMul_congr_right (transpose A m s) s m m iso))

theorem energy_trace (G H A m s : PTm n)
    (nz : Γ ⊢[PRAAx] nonzero (determinant H s))
    (gram : Γ ⊢[PRAAx] matEq (metricGram G A m s) H s s) :
    Γ ⊢[PRAAx] matTrace (matMul A (rectMetricAdjoint G H A m s) m s m) m ≐ natCode s :=
  (matTrace_mul_cyclic _ _ m s).eqTrans
    ((matTrace_congr_matEq (induced_left_inverse G H A m s nz gram)).eqTrans (matTrace_id s))

theorem induced_projector (G A m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul A (rectMetricAdjoint G (metricGram G A m s) A m s) m s m)
      (metricProjector G A m s) m m := by
  let B := ratInv (metricGram G A m s) s
  let X := transpose A m s
  exact matEq_trans (matEq_symm (matMul_assoc A _ G m s m m))
    (matMul_congr_left G m m m (matEq_symm (matMul_assoc A B X m s s m)))

#print axioms induced_left_inverse
#print axioms translate_gram
#print axioms induced_projector

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
