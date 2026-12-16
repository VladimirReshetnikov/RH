import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarBlockTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarMovement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarGridAction

/-! # Scalar checks on a single frame before either correction is chosen -/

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

/-- These tests are independent of the chosen anchors, correction
columns and the other frame in a comparison. -/
def scalarData (K J : PTm n) (Z : Closing) (C : Motion) (W : GramFamily)
    (P : Padding) (F : KernelFamily) (N x : PTm n) :=
  let h := inst1 F.degree x
  let E := inst1 F.fieldData x
  let p := N*h
  let b := inst1 C.dimension x
  let B := bodyScalar K p b h
  let D := evaluator E N h
  let u := inst1 W.ambient x
  let v := inst1 F.cols x
  matEq (matMul J J h h h) (identityMat h) h h ⋏
    projectedAction K (adjointTable D J p h) B D p b h ⋏
    balanced B J (inst1 C.halfForm x) b h ⋏
    respectsRect B (evaluator E u h) (inst1 C.sourceMap x) b (u*h) h ⋏
    respectsRect B (evaluator E v h) (inst1 P.embedding x) b (v*h) h ⋏
    isBlockAlgMat E (inst1 F.unit x) N N h (inst1 P.matrix x) ⋏
    pairsRegular E J (inst1 Z.pairing x) h

def adjugateAction (P : Padding) (F : KernelFamily) (N x : PTm n) :=
  let h := inst1 F.degree x
  let D := evaluator (inst1 F.fieldData x) N h
  respectsRect D D (inst1 P.adjugate x) (N*h) (N*h) h

theorem adjugate_of_data
    (pad : Γ ⊢[PRAAx] P.checks C F T N x)
    (data : Γ ⊢[PRAAx] Z.data C P F I N x)
    (sca : Γ ⊢[PRAAx] scalarData K J Z C W P F N x) :
    Γ ⊢[PRAAx] adjugateAction P F N x := by
  unfold Padding.checks at pad
  ipra_rcases pad as ⟨_,_,prod,_,_,_,_,_,nz,_⟩
  unfold Closing.data at data
  ipra_rcases data as ⟨_,_,_,_,act,_⟩
  unfold scalarData at sca
  ipra_rcases sca as ⟨_,_,_,_,_,block,_⟩
  exact respects_adjugate act.andE₁ act.andE₂.andE₂.andE₁ block nz prod

#print axioms adjugate_of_data

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
