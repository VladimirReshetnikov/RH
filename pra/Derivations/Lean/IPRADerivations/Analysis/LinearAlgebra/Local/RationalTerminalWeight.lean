import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTerminalUnit
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.PrimePartProduct

/-! # The determinant contribution of a principal endpoint

For JK = qI, the weight of J divides q^m. If J and K annihilate
complementary projectors modulo q, the q-part of the opposite
shifted square supplies exactly the missing factor. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePartSum (part divisor_times_part)
open RationalBorderScale (border_abs)
open RationalDeterminantTransfer (weight_product)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect primeSolution)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q J K U m E e B : PTm n}

theorem scalar_product_weight (ij : Γ ⊢[PRAAx] integerRect J m m)
    (ik : Γ ⊢[PRAAx] integerRect K m m)
    (fac : Γ ⊢[PRAAx] matEq (matMul J K m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m) :
    Γ ⊢[PRAAx] weight J m * weight K m ≐ pw q m :=
  magnitude_product ij ik (rationalEq_trans (rationalEq_symm (determinant_matMul J K m))
    (determinant_congr_matEq _ _ m fac)) (border_abs q m)

theorem part_of_unit_quotient (hq : Γ ⊢[PRAAx] prime q)
    (ij : Γ ⊢[PRAAx] integerRect J m m) (ib : Γ ⊢[PRAAx] integerRect B m m)
    (div : Γ ⊢[PRAAx] dvd (weight J m) (pw q m))
    (iy : Γ ⊢[PRAAx] integerRect (primeSolution q J B m m m) m m)
    (unit : Γ ⊢[PRAAx] neg (dvd q (weight (primeSolution q J B m m m) m))) :
    Γ ⊢[PRAAx] weight J m * part q (weight B m) ≐ pw q m :=
  divisor_times_part hq div (weight_product ij iy ib (primeSolution_scaled J B m m m hq)) unit

theorem terminal_weight (hq : Γ ⊢[PRAAx] prime q) (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (rk : Γ ⊢[PRAAx] inRegAlg E e m K) (ru : Γ ⊢[PRAAx] inRegAlg E e m U)
    (ij : Γ ⊢[PRAAx] integerRect J m m) (ik : Γ ⊢[PRAAx] integerRect K m m)
    (iu : Γ ⊢[PRAAx] integerRect U m m) (proj : Γ ⊢[PRAAx] projects q U m)
    (fac : Γ ⊢[PRAAx] matEq (matMul J K m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m)
    (ku : Γ ⊢[PRAAx] orthogonal q K U m) (jw : Γ ⊢[PRAAx] orthogonal q J (complement U m) m) :
    Γ ⊢[PRAAx] weight J m * part q (weight (shiftedSquare q (complement U m) m) m) ≐ pw q m :=
  part_of_unit_quotient hq ij (shiftedSquare_integer q (complement_integer iu))
    (dvd_of_multiple (scalar_product_weight ij ik fac).eqSymm)
    (shifted_quotient_integer hq ij (complement_integer iu) jw)
    (terminal_unit hq alg rk ru ij ik iu proj fac ku jw)

#print axioms scalar_product_weight
#print axioms part_of_unit_quotient
#print axioms terminal_weight

end LeanProofs.IPRA.Analysis.RationalResidueProjector
