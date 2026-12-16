import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestFamilyBound

/-! # Transferring a discriminant test to an independent subfamily

A diagonal cap restricts to the same cap. At full width
the selector changes the Gram determinant by the square of a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (testFamily)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalLE eq_le transitive)
open RationalArithmetic (multiply)
open RationalBlockTriangular (zeroMat)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_multiply_congr rationalEq_refl)
open RationalExceptionalImage (selector minor certificate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {C H E J R X b p q e N f c d : PTm n}

def testBound (U e q N f c d : PTm n) :=
  (le q (two*f) ⋏ RationalDeterminantOrder.diagLe U (border N e) e) ⋎
  (e ≐ q ⋏ rationalLE (multiply (natCode (pw d two)) (scalarAbs (determinant U e)))
    (natCode (pw c two)))

theorem transfer {A : PTm n}
    (rk : Γ ⊢[PRAAx] RationalIntegralProjection.rank (transpose A e q) q e ≐ q)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e q N f c d) :
    Γ ⊢[PRAAx] testFamily (metricGram H (matMul E (selector A e q) b e q) b q) q N f c d := by
  unfold testBound at budget
  ipra_rcases budget as ⟨small,diag⟩ | ⟨full,det⟩ with [rk]
  · exact .orI₁ (.andI small (select_diagonal rk diag))
  have orth := preserve rk
  have eq := abs_congr (full_gram H E b full orth)
  exact .orI₂ (transitive (eq_le (rationalEq_multiply_congr (rationalEq_refl _) eq)) det)

def valid (H E C X R b p q N f c d : PTm n) :=
  matEq (values H E C b q p) (zeroMat q p) q p ⋏
  integerMatrix R q ⋏ nonzero (determinant R q) ⋏ matEq (pairing H E X b q) R q q ⋏
  testFamily (metricGram H E b q) q N f c d

theorem restrict (orth : Γ ⊢[PRAAx] matEq (values H E C b e p) (zeroMat e p) e p)
    (budget : Γ ⊢[PRAAx] testBound (metricGram H E b e) e q N f c d)
    (data : Γ ⊢[PRAAx] certificate (values H E X b e q) R e q) :
    let A := values H E X b e q
    let J := selector A e q
    Γ ⊢[PRAAx] valid H (matMul E J b e q) C X (minor A R e q) b p q N f c d := by
  intro A J
  unfold certificate at data
  ipra_rcases data as ⟨rk,ir,nz,eq⟩
  exact .andI (kills J q orth) (.andI ir (.andI nz (.andI
    (matEq_trans (evaluate H E J X b e q q) eq) (transfer rk budget))))

#print axioms restrict

end LeanProofs.IPRA.Analysis.RationalSelectedTests
