import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectorIsometry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalExceptionalImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedTests

/-! # Restricting the tests to the independent pairing rows

A coordinate selector is an isometry for the identity metric.
The new tests retain the scalar Gram matrix and kill exactly
the required common columns. Their pairing minor is integral
and nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalExceptionalImage (selector minor certificate)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (isometry subst_columnSelector)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A C H E J R X b p q e N : PTm n}

def forms (H E b e : PTm n) := matMul (transpose E b e) H e b b
def values (H E X b e q : PTm n) := matMul (forms H E b e) X e b q

theorem preserve (h : Γ ⊢[PRAAx] rank (transpose A e q) q e ≐ q) :
    let J := selector A e q
    Γ ⊢[PRAAx] matEq (matMul (transpose J e q) J q e q) (identityMat q) q q := by
  have eq := isometry _ (transpose A e q) _ e (sym (Γ := Γ) q) (pivots q)
  dsimp only at eq
  unfold rank at h
  ipra_rw [h] at eq using [subst_matEq,subst_matMul,subst_identityMat,subst_transpose,subst_columnSelector]
  exact eq

theorem evaluate (H E J X b e q p : PTm n) :
    Γ ⊢[PRAAx] matEq (values H (matMul E J b e q) X b q p)
      (matMul (transpose J e q) (values H E X b e p) q e p) q p :=
  matEq_trans (matMul_congr_left _ q b p (selected_rows H E J b e q))
    (matMul_assoc _ _ _ q e b p)

theorem kills (J q : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (values H E C b e p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (values H (matMul E J b e q) C b q p) (zeroMat q p) q p :=
  matEq_trans (evaluate H E J C b e q p)
    (matEq_trans (matMul_congr_right _ q e p orth) (matMul_zero_right q e p _))

def good (H E C X R b p q N : PTm n) :=
  matEq (values H E C b q p) (zeroMat q p) q p ⋏
  integerMatrix R q ⋏ nonzero (determinant R q) ⋏ matEq (pairing H E X b q) R q q ⋏
  matEq (metricGram H E b q) (border N q) q q

theorem select (orth : Γ ⊢[PRAAx] matEq (values H E C b e p) (zeroMat e p) e p)
    (gram : Γ ⊢[PRAAx] matEq (metricGram H E b e) (border N e) e e)
    (data : Γ ⊢[PRAAx] certificate (values H E X b e q) R e q) :
    let A := values H E X b e q
    let J := selector A e q
    Γ ⊢[PRAAx] good H (matMul E J b e q) C X (minor A R e q) b p q N := by
  intro A J
  unfold certificate at data
  ipra_rcases data as ⟨rk,ir,nz,eq⟩
  exact .andI (kills J q orth) (.andI ir (.andI nz (.andI
    (matEq_trans (evaluate H E J X b e q q) eq) (scalar_gram gram (preserve rk)))))

#print axioms select

end LeanProofs.IPRA.Analysis.RationalSelectedTests
