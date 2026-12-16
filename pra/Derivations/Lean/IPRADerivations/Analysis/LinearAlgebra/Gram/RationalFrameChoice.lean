import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDoubleCoset
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameResidueReduction

/-! # Individual lift data for selecting representatives of a fixed label -/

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

/-- Coordinate data common to candidates for one label. The two decoding
programs take the class index and the residue key respectively, each
with the same context for the query and label. -/
structure Data (n : ℕ) where
  forms : PTm 2
  decode : PTm 2
  context : PTm n
  action : PTm n
  columns : PTm n
  pad : PTm n
  padImage : PTm n
  padWidth : PTm n
  frameCoeff : PTm n
  padCoeff : PTm n
  selector : PTm n
  top : PTm n
  mark : PTm n
  width : PTm n

structure Lift (n : ℕ) where
  index : PTm n
  matrix : PTm n
  reduction : PTm n
  step : PTm n
  action : PTm n
  middle : PTm n

def formAt (D : Data n) (X : Lift n) := inst2 D.forms X.index D.context

def admissible (D : Data n) (X : Lift n) (W M p b t h : PTm n) :=
  let q := p+(b+p)
  matrixLift (metric W p b) (metric (formAt D X) p b) X.reduction X.matrix X.step M q ⋏
    reducedAt D.decode D.context X.reduction D.columns M q t ⋏
    padded D.action X.action X.matrix D.columns D.pad D.padImage D.frameCoeff D.padCoeff p b t D.padWidth h ⋏
    splitAction X.action X.middle p b h

def reference (D : Data n) (p b t : PTm n) :=
  let q := p+(b+p)
  integerRect D.columns q t ⋏
    matEq (matMul D.columns D.selector q t D.width)
      (stack D.top D.mark (zeroMat p D.width) p b D.width) q D.width

def definite (D : Data n) (X : Lift n) (b : PTm n) :=
  let G := formAt D X
  symmetric G b ⋏ positivePivots G b ⋏ integerMatrix G b

theorem same_form (D : Data n) (X Y : Lift n) :
    Γ ⊢[PRAAx] X.index ≐ Y.index ⟶ formAt D Y ≐ formAt D X := by
  refine .impI ?_
  have e : (X.index ≐ Y.index) :: Γ ⊢[PRAAx] X.index ≐ Y.index := Prf.hyp0
  unfold formAt
  ipra_rw [e] using [subst_inst2]

#print axioms same_form

end FrameChoice

end LeanProofs.IPRA.Analysis.RationalSplitColumn
