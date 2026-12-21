import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixIntegralityTactic

/-! # Tests for `ipra_mat_integral` -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.MatrixIntegralityTacticTests

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixAlgebra (integralRect wellFormedRect matEq matMul identityMat)
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat)
open RationalBlockTriangular (matAdd matNeg zeroMat blockUpperTri)
open RationalBlockMatrices (hcatMat vcatMat blockDiagMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p s A B C M N K : PTm n}

theorem scaledDifference (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M K)
    (h : Γ ⊢[PRAAx] integral p s ⋏ integralRect p B M K) :
    Γ ⊢[PRAAx] integralRect p (matSub (identityMat M)
      (scaleMat s (matMul A (transpose B M K) M K M) M M) M M) M M := by
  fail_if_success ipra_mat_integral [h.andE₁]
  fail_if_success ipra_mat_integral [h.andE₂]
  fail_if_success
    clear hp
    ipra_mat_integral [h.andE₁, h.andE₂]
  ipra_mat_integral [h.andE₁, h.andE₂]

-- Check the prime and both dimensions before accepting a supplied fact.
example {q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] integralRect p A M K)
    (hB : Γ ⊢[PRAAx] integralRect q B K N ⋏ integralRect p B N K ⋏ integralRect p B K N) :
    Γ ⊢[PRAAx] integralRect p (matMul A B M K N) M N := by
  fail_if_success ipra_mat_integral [hB.andE₁, hB.andE₂.andE₁]
  ipra_mat_integral [hB.andE₂.andE₂]

-- Concatenating and transposing integral matrices needs no primality assumption.
example (hA : Γ ⊢[PRAAx] integralRect p A M N) (hB : Γ ⊢[PRAAx] integralRect p B M K) :
    Γ ⊢[PRAAx] integralRect p (vcatMat (transpose (hcatMat A B M N K) M (N + K))
      (transpose A M N) (N + K) N M) ((N + K) + N) M := by
  ipra_mat_integral

example (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N) :
    Γ ⊢[PRAAx] integralRect p
      (matAdd (blockUpperTri (identityMat M) A (zeroMat N N) M N)
        (matNeg (blockDiagMat (identityMat M) (identityMat N) M N) (M + N) (M + N))
        (M + N) (M + N)) (M + N) (M + N) := by
  ipra_mat_integral

-- Knowing the product is integral does not require integrality of its factors.
theorem transportedProduct (hp : Γ ⊢[PRAAx] prime p) (hA : Γ ⊢[PRAAx] integralRect p A M N)
    (e : Γ ⊢[PRAAx] matEq (matMul B C M K N) A M N) :
    Γ ⊢[PRAAx] integralRect p (matMul B C M K N) M N := by
  fail_if_success ipra_mat_integral
  ipra_mat_integral using e

-- An arbitrary code needs a separate well-formedness proof.
example (hp : Γ ⊢[PRAAx] prime p) (e : Γ ⊢[PRAAx] matEq A B M N)
    (h : Γ ⊢[PRAAx] wellFormedRect A M N ⋏ integralRect p B M N) :
    Γ ⊢[PRAAx] integralRect p A M N := by
  fail_if_success ipra_mat_integral [h.andE₂] using e
  ipra_mat_integral [h.andE₁, h.andE₂] using e

#print axioms scaledDifference
#print axioms transportedProduct

end LeanProofs.IPRA.Analysis.MatrixIntegralityTacticTests
