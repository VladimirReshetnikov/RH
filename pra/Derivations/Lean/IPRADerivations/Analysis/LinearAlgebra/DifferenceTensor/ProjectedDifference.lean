import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceCap
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnTransport

/-! # Projected images of finite grid differences

Apply a scaled isometry A, then an orthogonal projection. Bound the
squared lengths and the local clearing cost for every rectangular
test on this same image. The local estimate allows denominators in
the projected map. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalLocalInversion (scaleMat)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalIndependentColumns (columnCap scaled_cap projected_cap)
open RationalLocalClearing (clearCost cost_integral_right cost_product)
open RationalLocalOptimalCarry (clearCost_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def projected (G V A L r c z f : PTm n) :=
  let m := c*pw (succ z) f
  let k := c*pw z f
  matMul (metricProjector G V L r) (matMul A (rational c z f) L m k) L L k

theorem projected_cost (p T G V A N L r c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let P := metricProjector G V L r
    let U := matMul T P N L L
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] le (clearCost p (matMul T Y N L k) N k)
      (clearCost p (matMul U A N L m) N m) := by
  intro m k P U Y
  let X := rational c z f
  have eq : Γ ⊢[PRAAx] matEq (matMul (matMul U A N L m) X N m k) (matMul T Y N L k) N k :=
    matEq_trans (matMul_assoc U A X N L m k) (matMul_assoc T P (matMul A X L m k) N L L k)
  exact le_congr (clearCost_congr_matEq p _ _ N k hp eq) (.eqRefl _)
    (cost_integral_right p _ X N m k hp (rational_integral p c z f hp))

theorem projected_bounds (p T G V A s N L r c z f : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram G V L r) r))
    (pos : Γ ⊢[PRAAx] rationalLE scalarZero s)
    (sim : Γ ⊢[PRAAx] matEq (metricGram G A L (c*pw (succ z) f))
      (scaleMat s (identityMat (c*pw (succ z) f)) (c*pw (succ z) f) (c*pw (succ z) f))
      (c*pw (succ z) f) (c*pw (succ z) f)) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let P := metricProjector G V L r
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] columnCap G Y L k (multiply s (natCode (pw two f))) ⋏
      le (clearCost p (matMul T Y N L k) N k)
        (clearCost p (matMul T P N L L) N L + clearCost p A L m) := by
  intro m k P Y
  have cap := (source_columns p c z f hp hc hz).andE₂.andE₂
  exact .andI (projected_cap G V _ _ L r k sym piv nz
    (scaled_cap G A _ _ s _ L m k sim pos cap))
    (le_trans (projected_cost p T G V A N L r c z f hp) (cost_product p _ A N L m hp))

#print axioms projected_cost
#print axioms projected_bounds

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
