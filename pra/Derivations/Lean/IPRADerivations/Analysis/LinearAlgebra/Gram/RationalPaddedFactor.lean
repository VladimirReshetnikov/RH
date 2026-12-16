import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorLeft
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorAdditive
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct

/-! # Factor a difference of extended matrices through a padded matrix -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matMul_matKron matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric regRep subst_regRep regRep_algMul
  isRatAlg isCommRatAlg subst_isRatAlg inRegAlg subst_inRegAlg algCoords regRep_congr_matEq stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a W D A B V X Y v N h j m r z : PTm n}
variable {G M T p δ J : PTm n}
open RationalIntegralBlocks (integerRect integerBasis integer_mul)
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat)
open GaussianRationalSyntheticBounds (natCode)

def paddedFactor (E V D v N h : PTm n) := matMul (linear E V v N h) D (v*h) (N*h) (N*h)

ipra_subst paddedFactor [subst_matMul,subst_linear]

theorem factor_integer (basis : Γ ⊢[PRAAx] integerBasis E h)
    (iv : Γ ⊢[PRAAx] integerRect V (v*h) N) (id' : Γ ⊢[PRAAx] integerRect D (N*h) (N*h)) :
    Γ ⊢[PRAAx] integerRect (paddedFactor E V D v N h) (v*h) (N*h) :=
  integer_mul (linear_integer basis iv) id'

theorem factor_difference (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (reg : Γ ⊢[PRAAx] inRegAlg E a h W)
    (hd : Γ ⊢[PRAAx] matEq (matMul D Y (N*h) (N*h) (N*h)) (blockMetric δ N h) (N*h) (N*h))
    (hw : Γ ⊢[PRAAx] matEq W (scaleMat (natCode M) δ h h) h h)
    (eq : Γ ⊢[PRAAx] matEq (matSub A B (v*h) N)
      (matMul (blockMetric W v h) V (v*h) (v*h) N) (v*h) N) :
    let m := v*h
    let r := N*h
    Γ ⊢[PRAAx] matEq (matSub (linear E A v N h) (linear E B v N h) m r)
      (scaleMat (natCode M) (matMul (paddedFactor E V D v N h) Y m r r) m r) m r := by
  refine matEq_trans (matEq_symm (linear_sub E A B v N h)) (matEq_trans (linear_congr E eq) ?_)
  refine matEq_trans (matEq_symm (linear_left V v N alg reg)) ?_
  exact matEq_trans (matEq_symm (linear_scalar V v N alg.andE₁ reg))
    (padded_product _ _ hd hw)

#print axioms factor_integer
#print axioms factor_difference

end LeanProofs.IPRA.Analysis.RationalSplitColumn
