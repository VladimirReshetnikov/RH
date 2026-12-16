import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Restricting a scalar Gram matrix to orthonormal columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl)
open RationalLocalInversion (scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_gram {H E J b e q N : PTm n}
    (gram : Γ ⊢[PRAAx] matEq (metricGram H E b e) (border N e) e e)
    (orth : Γ ⊢[PRAAx] matEq (matMul (transpose J e q) J q e q) (identityMat q) q q) :
    Γ ⊢[PRAAx] matEq (metricGram H (matMul E J b e q) b q) (border N q) q q := by
  refine matEq_trans (matEq_symm (pairing_isometry H (border N e) E J J b e q gram)) ?_
  have h := scaleMat_mul_left (Γ := Γ) (natCode N) (transpose J e q) (identityMat e) q e e
  exact matEq_trans (matMul_congr_left J q e q h)
    (matEq_trans (scaleMat_mul_right _ _ J q e q)
      (scaleMat_congr_matEq (rationalEq_refl _)
        (matEq_trans (matMul_congr_left J q e q (matMul_id_right _ q e)) orth)))

theorem selected_rows (H E J b e q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (matMul E J b e q) b q) H q b b)
      (matMul (transpose J e q) (matMul (transpose E b e) H e b b) q e b) q b :=
  matEq_trans (matMul_congr_left H q b b (transpose_matMul E J b e q))
    (matMul_assoc _ _ H q e b b)

#print axioms scalar_gram
#print axioms selected_rows

end LeanProofs.IPRA.Analysis.RationalSelectedTests
