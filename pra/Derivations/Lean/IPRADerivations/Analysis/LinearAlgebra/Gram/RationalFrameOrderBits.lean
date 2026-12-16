import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameActionBits
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTermOrder

/-! # Bounded test for a scalar-linear double action within one class -/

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

def termTest (U V : OrbitMap n) (W G M R T s J K r p b X Y A S E F h a c : PTm n) : BFm n :=
  let q := p+(b+p)
  let L := V.quotient U p b
  let B := U.rightMap V X Y A p b
  .and (.eq a c) (.and (respectsB S S L.matrix q h)
    (.and (respectsB E F B.matrix q h) (L.doubleActionB B W G M R T s J K r p b X Y)))

theorem termTest_spec (U V : OrbitMap n) (W G M R T s J K r p b X Y A S E F h a c : PTm n) :
    let q := p+(b+p)
    let L := V.quotient U p b
    let B := U.rightMap V X Y A p b
    Γ ⊢[PRAAx] Fm.iff (bit (U.termTest V W G M R T s J K r p b X Y A S E F h a c) var ≐ one)
      (a ≐ c ⋏ respects S S L.matrix q h ⋏ respects E F B.matrix q h ⋏
        L.doubleAction B W G M R T s J K r p b X Y) := by
  have spec := bounded_reflection (Γ := Γ) (U.termTest V W G M R T s J K r p b X Y A S E F h a c) var
  rw [Fm.subst_id] at spec
  exact spec

#print axioms termTest_spec

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
