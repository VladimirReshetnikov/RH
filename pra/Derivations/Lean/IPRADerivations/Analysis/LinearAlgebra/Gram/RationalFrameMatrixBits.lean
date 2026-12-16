import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameClassTransport

/-! # Bounded formulas for level maps between integral lattices -/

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

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open RationalOrthogonalBasis (matEqB rationalEqB)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (inversePair)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalGaussianEmbedding (scalarOne)
open RationalBlockTriangular (matNeg)

namespace OrbitMap

open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (denominatorOf)

def integerB (A m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m)
    (.eq (denominatorOf (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))) one))

def respectsB (K L X q h : PTm n) : BFm n :=
  matEqB (matMul X L q q (q*h)) (extend K X q q q h) q (q*h)

def congruentB (U A M q : PTm n) : BFm n :=
  matEqB U (matAdd (identityMat q) (scaleMat (natCode M) A q q) q q) q q

def levelB (G H B A M q : PTm n) : BFm n :=
  .and (integerB A q) (.and (congruentB B A M q) (matEqB (metricGram G B q q) H q q))

def inverseB (B L b : PTm n) : BFm n :=
  .and (integerB B b) (.and (integerB L b) (matEqB (matMul B L b b b) (identityMat b) b b))

theorem formula_integerB (A m : PTm n) :
    formula (integerB A m) = integerMatrix A m := rfl

theorem formula_respectsB (K L X q h : PTm n) :
    formula (respectsB K L X q h) = respects K L X q h := rfl

theorem formula_levelB (G H B A M q : PTm n) :
    formula (levelB G H B A M q) = atLevel G H B A M q := rfl

theorem formula_inverseB (B L b : PTm n) :
    formula (inverseB B L b) = inversePair B L b := rfl

#print axioms formula_integerB
#print axioms formula_levelB
#print axioms formula_inverseB

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
