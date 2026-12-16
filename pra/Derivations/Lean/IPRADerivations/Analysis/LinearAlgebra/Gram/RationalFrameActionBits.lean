import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatrixBits
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDoubleAction

/-! # Bounded formulas for admissible shears and their two-sided action -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.OrbitMap

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RationalBlockTriangular (zeroMat)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (matEqB rationalEqB)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ}

def allowedB (U : OrbitMap n) (G M R T p b s : PTm n) : BFm n :=
  let q := p+(b+p)
  let W := metric G p b
  let Z := stack R T (zeroMat p s) p b s
  let spec := BFm.and (integerB U.step q) (.and (congruentB U.matrix U.step M q)
    (.and (rationalEqB (determinant U.matrix q) scalarOne)
      (matEqB (metricGram W U.matrix q q) W q q)))
  .and spec (.and (matEqB (matMul U.matrix Z q q s) Z q s)
    (matEqB U.matrix (shear U.row U.corner U.column p b) q q))

def doubleActionB (L B : OrbitMap n) (W G M R T s J K r p b X Y : PTm n) : BFm n :=
  let q := p+(b+p)
  .and (L.allowedB W M R T p b s) (.and (B.allowedB G M J K p b r)
    (matEqB (matMul (matMul L.matrix X q q q) B.matrix q q q) Y q q))

theorem formula_allowedB (U : OrbitMap n) (G M R T p b s : PTm n) :
    formula (U.allowedB G M R T p b s) = U.allowed G M R T p b s := rfl

theorem formula_doubleActionB (L B : OrbitMap n) (W G M R T s J K r p b X Y : PTm n) :
    formula (L.doubleActionB B W G M R T s J K r p b X Y) =
      L.doubleAction B W G M R T s J K r p b X Y := rfl

#print axioms formula_allowedB
#print axioms formula_doubleActionB

end LeanProofs.IPRA.Analysis.RationalSplitColumn.OrbitMap
