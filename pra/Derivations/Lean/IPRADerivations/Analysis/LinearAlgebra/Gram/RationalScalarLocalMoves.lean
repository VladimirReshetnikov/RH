import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarNormalMoves
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarClosingStep

/-! # Use one set of scalar checks for every pair of anchor addresses -/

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


open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace OrbitMap

variable {K : PTm n}

open RationalStarAlgebraTraceForm (isCommRatAlg isRatAlg inRegAlg)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
variable {J : PTm n}

open RationalBlockAlgebraDeterminant (subst_isBlockAlgMat)

ipra_subst restrictAction [subst_matMul,subst_extend]
ipra_subst bodyScalar [subst_restrictAction,subst_midOut,subst_bodyIn]
ipra_subst scalarData [subst_inst1,subst_matEq,subst_matMul,subst_identityMat,subst_bodyScalar,
  subst_projectedAction,subst_adjointTable,subst_evaluator,subst_balanced,subst_respectsRect,
  subst_isBlockAlgMat,subst_pairsRegular]

theorem full_of_data (y a c : PTm n)
    (setup : Γ ⊢[PRAAx] C.setup W x)
    (pad : Γ ⊢[PRAAx] P.checks C F T N x)
    (data : Γ ⊢[PRAAx] Z.data C P F I N x)
    (sca : Γ ⊢[PRAAx] scalarData K J Z C W P F N x) :
    Γ ⊢[PRAAx] fullBlocks K Z C W P F I N x y a c :=
  .andI (normal_of_data a c setup pad data sca) (central_of_data y pad data sca)

#print axioms full_of_data

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
