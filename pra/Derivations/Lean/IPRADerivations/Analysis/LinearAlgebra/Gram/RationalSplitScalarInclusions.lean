import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitScalarAssembly
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMiddleMarked
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarRightCancel

/-! # The three coordinate inclusions preserve the assembled scalar action -/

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

open RationalKroneckerProduct (matKron_id)
namespace OrbitMap

variable {K H I F p b h : PTm n}

theorem respects_headIn (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] respectsRect K H (headIn p b) (p+(b+p)) p h :=
  respectsRect_stack act (respects_identity H p h)
    (respectsRect_zero I H b p h) (respectsRect_zero F H p p h)

theorem respects_bodyIn (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] respectsRect K I (bodyIn p b) (p+(b+p)) b h :=
  respectsRect_stack act (respectsRect_zero H I p b h)
    (respects_identity I b h) (respectsRect_zero F I p b h)

theorem respects_footIn (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] respectsRect K F (footIn p b) (p+(b+p)) p h :=
  respectsRect_stack act (respectsRect_zero H F p p h)
    (respectsRect_zero I F b p h) (respects_identity F p h)

theorem splitAction_of_projection (act : Γ ⊢[PRAAx] projectedAction K H I F p b h) :
    Γ ⊢[PRAAx] splitAction K I p b h :=
  .andI (respects_bodyIn act) act.andE₂.andE₁

#print axioms respects_headIn
#print axioms respects_footIn
#print axioms splitAction_of_projection

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
