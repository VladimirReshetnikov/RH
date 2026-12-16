import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJacobiProduct
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalSplit

/-! # Jacobi's determinant identity for a complementary column family

Write Z = B T + Y K using a right inverse of [B Y]. If Z and Y
are orthogonal then the Gram determinant of Z is the determinant
of its pairing with B times det T. On the whole family the same
change of columns contributes (det T)². Eliminating det T gives
the identity without computing an inverse of the ambient metric.
The metric may be indefinite and the columns of Y may be dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.Analysis.RationalJacobi

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalGramFactors (disc)
open RationalJacobiCoordinates (coordinates gram_change)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalMetricPairing (pairing)
open RationalOrthogonalSplit (determinant_split_symm)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem complementary (H B Y Z L b p q : PTm n)
    (sh : Γ ⊢[PRAAx] symmetric H b)
    (orth : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose Z b p) H p b b) Y p b q)
      (zeroMat p q) p q)
    (inv : Γ ⊢[PRAAx] matEq (matMul (hcatMat B Y b p q) L b (p+q) b) (identityMat b) b b)
    (nz : Γ ⊢[PRAAx] nonzero (disc H Z b p)) :
    let s := determinant (pairing H Z B b p) p
    Γ ⊢[PRAAx] rationalEq (multiply (multiply s s) (disc H Y b q))
      (multiply (disc H Z b p) (disc H (hcatMat B Y b p q) b (p+q))) := by
  have eq := coordinates B Y Z L b p q inv
  have first := RationalJacobiProduct.factor H B Y Z _ _ b p q orth eq
  have split := determinant_split_symm H Z Y b p q sh orth
  have second := rationalEq_trans (rationalEq_symm split) (gram_change H B Y Z _ _ b p q eq)
  exact RationalJacobiScalar.cancel nz first second

#print axioms complementary

end LeanProofs.IPRA.Analysis.RationalJacobi
