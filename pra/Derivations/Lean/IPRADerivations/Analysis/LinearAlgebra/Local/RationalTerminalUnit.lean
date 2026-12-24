import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectorTerminal

/-! # The first quotient of a complementary pair is a local unit

The two integral quotients multiply to the factor whose determinant
is a unit modulo q. In particular the first quotient has unit weight. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalResidueProjector

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalIntegerDivisor (magnitude_product)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_identity primeSolution)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q J K U m E e A B F : PTm n}

theorem unit_left_of_product (ia : Γ ⊢[PRAAx] integerRect A m m)
    (ib : Γ ⊢[PRAAx] integerRect B m m) (iF : Γ ⊢[PRAAx] integerRect F m m)
    (prod : Γ ⊢[PRAAx] matEq (matMul A B m m m) F m m)
    (unit : Γ ⊢[PRAAx] neg (dvd q (weight F m))) :
    Γ ⊢[PRAAx] neg (dvd q (weight A m)) := by
  have wt := magnitude_product ia ib (rationalEq_trans (rationalEq_symm (determinant_matMul A B m))
    (determinant_congr_matEq _ _ m prod)) (absolute_weight iF)
  exact .impI (unit.wk.impE (dvd_congr wt.wk (dvd_mul_all _ .hyp0)))

theorem terminal_unit (hq : Γ ⊢[PRAAx] prime q) (alg : Γ ⊢[PRAAx] isCommRatAlg E e m)
    (rk : Γ ⊢[PRAAx] inRegAlg E e m K) (ru : Γ ⊢[PRAAx] inRegAlg E e m U)
    (ij : Γ ⊢[PRAAx] integerRect J m m) (ik : Γ ⊢[PRAAx] integerRect K m m)
    (iu : Γ ⊢[PRAAx] integerRect U m m) (proj : Γ ⊢[PRAAx] projects q U m)
    (fac : Γ ⊢[PRAAx] matEq (matMul J K m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m)
    (ku : Γ ⊢[PRAAx] orthogonal q K U m) (jw : Γ ⊢[PRAAx] orthogonal q J (complement U m) m) :
    Γ ⊢[PRAAx] neg (dvd q (weight (primeSolution q J
      (shiftedSquare q (complement U m) m) m m m) m)) :=
  unit_left_of_product (shifted_quotient_integer hq ij (complement_integer iu) jw)
    (shifted_quotient_integer hq ik iu ku) (factor_integer hq iu (integer_identity m) proj)
    (terminal_product hq alg rk ru fac) (pair_unit hq iu proj)

#print axioms unit_left_of_product
#print axioms terminal_unit

end LeanProofs.IPRA.Analysis.RationalResidueProjector
