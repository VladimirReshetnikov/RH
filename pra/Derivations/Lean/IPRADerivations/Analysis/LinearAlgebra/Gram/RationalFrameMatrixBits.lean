import IPRADerivations.Foundations.BoundedInduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameClassTransport

/-! # Bounded formulas for level maps between integral lattices -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalOrthogonalBasis (matEqB)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (inversePair)

variable {n : ℕ}

namespace OrbitMap

ipra_bounded integerMatrix (A m) as integerB formula_integerB
ipra_bounded respects (K L X q h) as respectsB formula_respectsB
  using [RationalOrthogonalBasis.formula_matEqB]

def congruentB (U A M q : PTm n) : BFm n :=
  matEqB U (matAdd (identityMat q) (scaleMat (natCode M) A q q) q q) q q

ipra_bounded atLevel (G H B A M q) as levelB formula_levelB
  using [formula_integerB, RationalOrthogonalBasis.formula_matEqB]
ipra_bounded inversePair (B L b) as inverseB formula_inverseB
  using [formula_integerB, RationalOrthogonalBasis.formula_matEqB]

#print axioms formula_integerB
#print axioms formula_levelB
#print axioms formula_inverseB

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
