import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBasisEvaluatorScalar
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSkewRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction

/-! # Reading a residue column as a block in dual coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integerBasis integerRect subst_integerBasis subst_integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_right matSub_congr_matEq)
open RationalSkew (weighted subst_weighted)
open RationalStarAlgebraTraceForm (regRep subst_regRep regRep_congr_matEq regRep_sub
  isCommRatAlg subst_isCommRatAlg inRegAlg subst_inRegAlg inRegAlg_regRep blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a h L B δ M x y z N i j R S X : PTm n}
open RationalBlockRank (regular_comm)
open RationalSplitColumn (regular_vector)
open RationalDivision (rationalEq_refl)

def represent (E L h z : PTm n) := matMul L (regRep E h z) h h h

def acts (E a L B δ M h : PTm n) :=
  isCommRatAlg E a h ⋏ inRegAlg E a h B ⋏ inRegAlg E a h δ ⋏
    matEq (matMul L B h h h) (scaleMat (natCode M) (weighted δ L δ h h) h h) h h

ipra_subst represent [subst_matMul,subst_regRep]
ipra_subst acts [subst_isCommRatAlg,subst_inRegAlg,subst_matEq,subst_matMul,subst_scaleMat,
  subst_natCode,subst_weighted]

theorem represent_sub (E L h x y : PTm n) :
    Γ ⊢[PRAAx] matEq (represent E L h (matSub x y h one))
      (matSub (represent E L h x) (represent E L h y) h h) h h :=
  matEq_trans (matMul_congr_right L h h h (regRep_sub E h x y)) (matMul_sub_right _ _ _ h h h)

theorem represent_mul (z : PTm n) (data : Γ ⊢[PRAAx] acts E a L B δ M h) :
    Γ ⊢[PRAAx] matEq (represent E L h (matMul B z h h one))
      (scaleMat (natCode M) (weighted δ (represent E L h z) δ h h) h h) h h := by
  unfold acts at data
  ipra_rcases data as ⟨alg,reg,hd,eq⟩
  let Z := regRep E h z
  have comm := regular_comm alg hd (inRegAlg_regRep E a h z alg.andE₁)
  refine matEq_trans (matMul_congr_right L h h h (regular_vector z alg.andE₁ reg)) ?_
  refine matEq_trans (matEq_symm (matMul_assoc L B Z h h h h)) ?_
  exact matEq_trans (matMul_congr_left Z h h h eq)
    (RationalSkew.weighted_right M δ L h comm)

#print axioms represent_sub
#print axioms represent_mul

end LeanProofs.IPRA.Analysis.RationalGrid
