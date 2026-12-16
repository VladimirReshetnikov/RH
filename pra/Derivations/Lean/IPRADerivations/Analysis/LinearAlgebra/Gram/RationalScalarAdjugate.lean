import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRegularMaps
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRightCancel

/-! # Scalar compatibility of a scaled inverse over a commutative algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_matKron)

variable {N a δ D : PTm n}

theorem respects_regular (N : PTm n)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (reg : Γ ⊢[PRAAx] inRegAlg E a h δ) :
    Γ ⊢[PRAAx] respectsRect (evaluator E N h) (evaluator E N h) (blockMetric δ N h)
      (N*h) (N*h) h :=
  evaluator_action alg (isBlockAlgMat_matKron (identityMat N) δ E a N N h reg)

theorem respects_adjugate
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h) (reg : Γ ⊢[PRAAx] inRegAlg E a h δ)
    (block : Γ ⊢[PRAAx] isBlockAlgMat E a N N h Y)
    (nz : Γ ⊢[PRAAx] nonzero (determinant Y (N*h)))
    (eq : Γ ⊢[PRAAx] matEq (matMul D Y (N*h) (N*h) (N*h)) (blockMetric δ N h) (N*h) (N*h)) :
    Γ ⊢[PRAAx] respectsRect (evaluator E N h) (evaluator E N h) D (N*h) (N*h) h :=
  respectsRect_cancel_right nz (evaluator_action alg block)
    (respectsRect_congr (respects_regular N alg reg) (matEq_symm eq))

#print axioms respects_regular
#print axioms respects_adjugate

end LeanProofs.IPRA.Analysis.RationalSplitColumn
