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

/-- The test on the projected grid has the same values as U on the source. -/
def reduces (T G V A U N L r c z f : PTm n) : Fm PTm n :=
  let m := c*pw (succ z) f
  let k := c*pw z f
  let X := rational c z f
  let F := matMul (matMul T (metricProjector G V L r) N L L) A N L m
  matEq (matMul F X N m k) (matMul U X N m k) N k

theorem reduced_test (T G V A U N L r c z f : PTm n)
    (eq : Γ ⊢[PRAAx] reduces T G V A U N L r c z f) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] matEq (matMul T Y N L k) (matMul U (rational c z f) N m k) N k := by
  intro m k Y
  let P := metricProjector G V L r
  let X := rational c z f
  exact matEq_trans (matEq_symm (matEq_trans (matMul_assoc (matMul T P N L L) A X N L m k)
    (matMul_assoc T P (matMul A X L m k) N L L k))) eq

theorem reduced_cost (p T G V A U N L r c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] reduces T G V A U N L r c z f) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] le (clearCost p (matMul T Y N L k) N k) (clearCost p U N m) := by
  intro m k Y
  have h := reduced_test T G V A U N L r c z f eq
  exact le_congr (clearCost_congr_matEq p _ _ N k hp h).eqSymm (.eqRefl _)
    (cost_integral_right p U _ N m k hp (rational_integral p c z f hp))

theorem reduced_integral (p T G V A U N L r c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] reduces T G V A U N L r c z f)
    (int : Γ ⊢[PRAAx] integralRect p U N (c*pw (succ z) f)) :
    Γ ⊢[PRAAx] integralRect p (matMul T (projected G V A L r c z f) N L (c*pw z f)) N (c*pw z f) :=
  integralRect_congr_matEq p _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (reduced_test T G V A U N L r c z f eq)
    (integralRect_matMul p U _ _ _ _ hp int (rational_integral p c z f hp))

theorem projected_cost (p T G V A N L r c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let P := metricProjector G V L r
    let U := matMul T P N L L
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] le (clearCost p (matMul T Y N L k) N k)
      (clearCost p (matMul U A N L m) N m) :=
  reduced_cost p T G V A _ N L r c z f hp (matEq_refl _ _ _)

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

#print axioms reduced_cost
#print axioms reduced_integral
#print axioms projected_cost
#print axioms projected_bounds

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
