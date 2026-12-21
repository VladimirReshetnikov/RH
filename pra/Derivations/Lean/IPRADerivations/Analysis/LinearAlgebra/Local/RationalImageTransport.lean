import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Transporting columns through a factored block

A = L P only tests columns through their image under P. If P X S = M P Y,
the stack [M Y; Z S] has the same image under [A, B] as [X; Z] S. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalImageTransport

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (matMul_hcat_vcat matAdd_congr_matEq)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_vcat
  rectTests integral_of_integer integer_of_rectTests)
open RationalMatrixDistributivity (matMul_add_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left integralRect_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeDivisibility (nat_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X Y Z S A B L T b m p k d M : PTm n}

theorem transport
    (eq : Γ ⊢[PRAAx] matEq (matMul P (matMul X S m p p) b m p)
      (scaleMat (natCode M) (matMul P Y b m p) b p) b p)
    (fac : Γ ⊢[PRAAx] matEq (matMul L P d b m) A d m)
    (src : Γ ⊢[PRAAx] matEq (matMul (hcatMat A B d m k) (vcatMat X Z m k p) d (m+k) p) T d p) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat A B d m k)
      (vcatMat (scaleMat (natCode M) Y m p) (matMul Z S k p p) m k p) d (m+k) p)
      (matMul T S d p p) d p := by
  have top := matEq_trans eq (matEq_symm (scaleMat_mul_left (natCode M) P Y b m p))
  have through : Γ ⊢[PRAAx] matEq (matMul (matMul A X d m p) S d p p)
      (matMul A (scaleMat (natCode M) Y m p) d m p) d p := by
    refine matEq_trans (matMul_assoc A X S d m p p) ?_
    refine matEq_trans (matMul_congr_left _ d m p (matEq_symm fac)) ?_
    refine matEq_trans (matMul_assoc L P _ d b m p) (matEq_trans (matMul_congr_right L d b p top) ?_)
    exact matEq_trans (matEq_symm (matMul_assoc L P _ d b m p)) (matMul_congr_left _ d m p fac)
  have split := matEq_trans (matEq_symm (matMul_hcat_vcat A B X Z d m k p)) src
  refine matEq_trans (matMul_hcat_vcat A B _ _ d m k p) (matEq_symm ?_)
  refine matEq_trans (matMul_congr_left S d p p (matEq_symm split)) ?_
  exact matEq_trans (matMul_add_left _ _ S d p p)
    (matAdd_congr_matEq through (matMul_assoc B Z S d k p p))

theorem integer_scale (M : PTm n) (iy : Γ ⊢[PRAAx] integerRect Y m p) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode M) Y m p) m p := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [iy] using
    [rectTests,subst_prime,subst_scaleMat,subst_natCode,subst_integralRect,subst_integerRect]
  exact integralRect_scaleMat _ _ _ _ _ hp (nat_integral _ _ hp) (integral_of_integer hp iy)

theorem integer_columns (M : PTm n) (iy : Γ ⊢[PRAAx] integerRect Y m p)
    (iz : Γ ⊢[PRAAx] integerRect Z k p) (is : Γ ⊢[PRAAx] integerMatrix S p) :
    Γ ⊢[PRAAx] integerRect
      (vcatMat (scaleMat (natCode M) Y m p) (matMul Z S k p p) m k p) (m+k) p :=
  integer_vcat (integer_scale M iy) (integer_mul iz is)

#print axioms transport
#print axioms integer_columns

end LeanProofs.IPRA.Analysis.RationalImageTransport
