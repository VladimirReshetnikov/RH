import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitScalarInclusions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarAdjointCongruence

/-! # The scalar action on a free summand, its conjugate dual and a middle module -/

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

variable {E J B N : PTm n}

def frameScalars (E J B N b h : PTm n) :=
  let D := evaluator E N h
  splitScalars (adjointTable D J (N*h) h) B D (N*h) b h

ipra_subst frameScalars [subst_splitScalars,subst_adjointTable,subst_evaluator]

theorem projected_frame (E J B N b h : PTm n) :
    let D := evaluator E N h
    Γ ⊢[PRAAx] projectedAction (frameScalars E J B N b h) (adjointTable D J (N*h) h)
      B D (N*h) b h :=
  projected_split _ _ _ _ _ _

theorem split_frame (E J B N b h : PTm n) :
    Γ ⊢[PRAAx] splitAction (frameScalars E J B N b h) B (N*h) b h :=
  splitAction_of_projection (projected_frame E J B N b h)

theorem projected_of_frame (eq : Γ ⊢[PRAAx] K ≐ frameScalars E J B N b h) :
    Γ ⊢[PRAAx] projectedAction K (adjointTable (evaluator E N h) J (N*h) h)
      B (evaluator E N h) (N*h) b h := by
  ipra_rw [eq] using [subst_projectedAction]
  exact projected_frame E J B N b h

#print axioms projected_of_frame
#print axioms split_frame

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
