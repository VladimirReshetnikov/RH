import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFactorSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingFactor

/-! # The trace of a quadratic generator in the ordinary tower

All five extensions leave the sum of the two conjugate actions
equal to the original trace times the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 53000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (trace)
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient)
open RationalBlockTriangular (matAdd)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra (matEq identityMat)
open RationalMatrixScaling (scaleMat)
open RationalMetricGraph.TraceOrder (binary cyclotomic)
open RationalMetricGraph.TraceFactor (scalarTrace extend_scalar quadratic_scalar scalar_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moving_trace (d X : PTm n) (π : QT n) :
    let P := movingFactor d X π
    let h := two*fullCount (num 18480) X
    Γ ⊢[PRAAx] matEq (matAdd P.action P.bar h h)
      (scaleMat (normalize (trace (ZT.ofNat one) π) one) (identityMat h) h h) h h := by
  have tr : Γ ⊢[PRAAx] (movingFactor d X π).scalarTrace
      (normalize (trace (ZT.ofNat one) π) one) :=
    extend_scalar (binary (binaryIndex X))
      (extend_scalar (cyclotomic (num 3) two (pw (num 3) (ternaryIndex X)))
        (extend_scalar (cyclotomic (num 5) (num 4) one)
          (extend_scalar (cyclotomic (num 7) (num 6) one)
            (extend_scalar (cyclotomic (num 11) (num 10) one)
              (quadratic_scalar (coefficient d) d π)))))
  exact scalar_at tr (dimension d X)

#print axioms moving_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
