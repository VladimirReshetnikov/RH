import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoice

/-! # Reindexing common frame data and individual lift programs -/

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

open RationalBlockTriangular (matNeg)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open OrbitMap (padded splitAction)

namespace FrameChoice

open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalIntegralBlocks (subst_integerRect)
open RationalSymmetricFactorization (subst_symmetric subst_positivePivots)
open OrbitMap (subst_padded subst_splitAction)

variable {l : ℕ}

def Data.reindex (D : Data n) (σ : Fin n → PTm l) : Data l :=
  let f := Syn.subst σ
  ⟨D.forms, D.decode, f D.context, f D.action, f D.columns, f D.pad, f D.padImage,
    f D.padWidth, f D.frameCoeff, f D.padCoeff, f D.selector, f D.top, f D.mark, f D.width⟩

def Lift.reindex (X : Lift n) (σ : Fin n → PTm l) : Lift l :=
  let f := Syn.subst σ
  ⟨f X.index, f X.matrix, f X.reduction, f X.step, f X.action, f X.middle⟩

theorem subst_admissible (σ : Fin n → PTm l) (D : Data n) (X : Lift n) (W M p b t h : PTm n) :
    (admissible D X W M p b t h).subst σ =
      admissible (D.reindex σ) (X.reindex σ) (Syn.subst σ W) (Syn.subst σ M)
        (Syn.subst σ p) (Syn.subst σ b) (Syn.subst σ t) (Syn.subst σ h) := by
  simp only [admissible,formAt,Data.reindex,Lift.reindex,Fm.subst_and,PTm.subst_add,
    subst_matrixLift,subst_metric,subst_inst2,subst_reducedAt,subst_padded,subst_splitAction]

theorem subst_reference (σ : Fin n → PTm l) (D : Data n) (p b t : PTm n) :
    (reference D p b t).subst σ =
      reference (D.reindex σ) (Syn.subst σ p) (Syn.subst σ b) (Syn.subst σ t) := by
  simp only [reference,Data.reindex,Fm.subst_and,PTm.subst_add,subst_integerRect,subst_matEq,
    subst_matMul,subst_stack,subst_zeroMat]

theorem subst_definite (σ : Fin n → PTm l) (D : Data n) (X : Lift n) (b : PTm n) :
    (definite D X b).subst σ = definite (D.reindex σ) (X.reindex σ) (Syn.subst σ b) := by
  simp only [definite,formAt,Data.reindex,Lift.reindex,Fm.subst_and,subst_inst2,
    subst_symmetric,subst_positivePivots,subst_integerMatrix]

#print axioms subst_admissible
#print axioms subst_reference
#print axioms subst_definite

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
