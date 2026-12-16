import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHalfGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestCoordinate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPaddedPairing

/-! # Dropping the last coordinate modulo the test rows

The first test reads the scaled final coordinate. Pair it with
half the unscaled trace rows to recover exactly the missing Gram
summand. Padding leaves all the other constraints unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalBorderMetric (cross_vcat)
open RationalLocalInversion (scaleMat)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSelectedTests (stackRows)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S X Y A N p h b e d U T : PTm n}

theorem projection_gram (J R a : PTm n) (st : Γ ⊢[PRAAx] symmetric T h)
    (dim : Γ ⊢[PRAAx] b ≐ p+h) (rows : Γ ⊢[PRAAx] e ≐ h+h)
    (src : Γ ⊢[PRAAx] matEq S (vcatMat X Y p h d) b d)
    (tests : Γ ⊢[PRAAx] matEq A (stackRows (scaleMat (natCode N) (reader p h) h b) U h b) e b) :
    let H := blockDiagMat J (scaleMat (natCode N) T h h) p h
    let Q := vcatMat R (matMul A S e b d) a e d
    let L := padMiddle (halfRows T Y h d) a h d e
    Γ ⊢[PRAAx] matEq (metricGram H S b d)
      (matAdd (metricGram J X p d) (symPair Q L (a+e) d) d d) d d := by
  intro H Q L
  have first := test_coordinate dim rows src tests
  have loss := matEq_trans (half_gram N Y d st)
    (matEq_symm (symPair_middle R (halfRows T Y h d) a rows first))
  have split := cross_vcat (Γ := Γ) J (scaleMat (natCode N) T h h) X Y X Y p h d d
  have change := metricGram_congr_matEq (matEq_refl H b b) src
  refine matEq_trans change (matEq_trans ?_ (matAdd_congr_matEq (matEq_refl _ d d) loss))
  ipra_rw [dim] using [subst_matEq,subst_metricGram,subst_matAdd]
  exact split

#print axioms projection_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph
