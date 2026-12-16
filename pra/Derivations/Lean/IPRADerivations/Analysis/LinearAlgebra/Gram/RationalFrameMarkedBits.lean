import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMatrixBits

/-! # Bounded test for an isomorphism of marked middle lattices -/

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

def markedIsoB (G H I N K B L A M b h r : PTm n) : BFm n :=
  .and (.and (levelB G H B A M b) (.and (respectsB I N B b h)
    (matEqB (matMul B K b b r) K b r))) (inverseB B L b)

theorem formula_markedIsoB (G H I N K B L A M b h r : PTm n) :
    formula (markedIsoB G H I N K B L A M b h r) =
      markedIso G H I N K B L A M b h r := rfl

def classTest (U V : OrbitMap n) (G H I N K M p b h r X Y A : PTm n) : BFm n :=
  markedIsoB G H I N K (U.middleChange V X Y p b) (V.middleChange U Y X p b)
    (midBlock (U.rightStep V X A p b) p b) M b h r

theorem classTest_spec (U V : OrbitMap n) (G H I N K M p b h r X Y A : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit (U.classTest V G H I N K M p b h r X Y A) var ≐ one)
      (markedIso G H I N K (U.middleChange V X Y p b) (V.middleChange U Y X p b)
        (midBlock (U.rightStep V X A p b) p b) M b h r) := by
  have spec := bounded_reflection (Γ := Γ) (U.classTest V G H I N K M p b h r X Y A) var
  rw [Fm.subst_id] at spec
  exact spec

#print axioms classTest_spec

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
