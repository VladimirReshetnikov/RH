import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

/-! # Displacements and lengths under a level isometry -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq subst_matAdd)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (quadForm)
open private matSub_add_cancel from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G U A M m : PTm n}

def levelIsometry (G U A M m : PTm n) :=
  integerMatrix A m ⋏
    matEq U (matAdd (identityMat m) (scaleMat (natCode M) A m m) m m) m m ⋏
    matEq (metricGram G U m m) G m m

ipra_subst levelIsometry [subst_integerMatrix,subst_matEq,subst_matAdd,subst_identityMat,
  subst_scaleMat,subst_natCode,subst_metricGram]

theorem displacement (X : PTm n) (h : Γ ⊢[PRAAx] levelIsometry G U A M m) :
    Γ ⊢[PRAAx] matEq (matSub (matMul U X m m one) X m one)
      (scaleMat (natCode M) (matMul A X m m one) m one) m one := by
  have e := matEq_trans (matMul_congr_left X m m one h.andE₂.andE₁)
    (matEq_trans (matMul_add_left _ _ X m m one)
      (matAdd_congr_matEq (matMul_id_left X m one) (scaleMat_mul_right _ A X m m one)))
  exact matEq_trans (matSub_congr_matEq (matEq_trans e (matAdd_comm _ _ m one))
    (matEq_refl X m one)) (matSub_add_cancel _ X m one)

theorem preserved_length (X : PTm n) (h : Γ ⊢[PRAAx] levelIsometry G U A M m) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul U X m m one) m) (quadForm G X m) := by
  have hi : Γ ⊢[PRAAx] lt zero one := le_refl one
  exact matEq_at (matEq_trans (metricGram_right_factor G U X m m one)
    (metricGram_congr_matEq h.andE₂.andE₂ (matEq_refl X m one))) hi hi

#print axioms displacement
#print axioms preserved_length

end LeanProofs.IPRA.Analysis.RationalLatticeBox
