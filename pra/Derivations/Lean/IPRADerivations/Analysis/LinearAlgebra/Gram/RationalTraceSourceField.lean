import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedColumns

/-! # Field linearity of the standard and pulled isotropic lists

Use the fixed coordinate inclusions before any chart is chosen.
A split of the original width into two cells does not change the
field-linear structure of the complete pair. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockMatrices (subst_hcatMat subst_vcatMat subst_subMat)
open RationalBlockPartitions (subst_upper subst_lower)
open RationalBlockRank (hcat_field)
open RationalBlockTriangular (subst_matNeg subst_zeroMat)
open RationalMatrixAlgebra
open RationalMetricGraph.Coordinates (negative_first pull_field seed_target_field)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a g t u h r X : PTm n}

theorem source_pair_field (dim : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (width : Γ ⊢[PRAAx] r ≐ t*h) (comm : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hx : Γ ⊢[PRAAx] isBlockAlgMat E a u u h X)
    (nx : Γ ⊢[PRAAx] nonzero (determinant X (u*h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u (t+t) h (sourcePair X (g*h) h r (u*h)) := by
  have hf := seed_target_field dim comm
  have hb := pull_field comm hx nx hf
  dsimp only [sourcePair,sourceColumns,inclusions]
  ipra_rw [width] using [subst_isBlockAlgMat,subst_hcatMat,subst_vcatMat,subst_subMat,
    subst_matNeg,subst_zeroMat,subst_upper,subst_lower,subst_matMul,subst_ratInv]
  exact hcat_field (negative_first hf (matEq_refl _ _ _)) (negative_first hb (matEq_refl _ _ _))

#print axioms source_pair_field

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
