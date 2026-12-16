import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastMotion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestProjection

/-! # Projecting the common cut onto the positive coordinates

The first test accounts for the entire discarded Gram summand.
The first rows of the exchanged map read the projected columns
without any correction by the constraints. -/

set_option autoImplicit false
set_option maxHeartbeats 960000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat hcatMat blockDiagMat)
open RationalBlockTriangular (zeroMat matAdd matAdd_congr_matEq matMul_zero_left matAdd_zero_right)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMetricGraph
open RationalProjectedLevel (constraints)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J N U A B C D G V X Y K p h a b e m k t : PTm n}

theorem coordinate_cut (s : TracePair n)
    (dim : Γ ⊢[PRAAx] b ≐ p+h) (cols : Γ ⊢[PRAAx] b ≐ s.v*h)
    (rows : Γ ⊢[PRAAx] e ≐ two*h) :
    let T := s.trace h
    let H := blockDiagMat J (scaleMat (natCode N) T h h) p h
    let W := forms H (s.tests h) b e
    let S := hcatMat C D b m k
    let d := m+k
    let Q := constraints A B C D W a b e m k
    let L := padMiddle (halfRows T Y h d) a h d e
    let O := hcatMat (identityMat p) (zeroMat p h) p p h
    (Γ ⊢[PRAAx] s.regular H h) →
    (Γ ⊢[PRAAx] s.motion H h N U (inclusion p h) (inverseLast U p h) (reader p h)) →
    (Γ ⊢[PRAAx] matEq S (vcatMat X Y p h d) b d) →
    (Γ ⊢[PRAAx] integerRect X p d) →
    (Γ ⊢[PRAAx] matEq (matMul G X t p d)
      (matAdd (hcatMat V (zeroMat t k) t m k) (matMul K Q t (a+e) d) t d) t d) →
    (Γ ⊢[PRAAx] Cut.projection A B C D H J W G V X K L a b e m k p t ⋏
      matEq X (matAdd (matMul O S p b d) (matMul (zeroMat p (a+e)) Q p (a+e) d) p d) p d) := by
  intro T H W S d Q L O reg move src int level
  have st := basisTraceGram_symmetric s.E s.a s.C h reg.andE₂.andE₁
  have tests := s.test_rows cols rows reg.andE₂.andE₂.andE₁ move
  have height : Γ ⊢[PRAAx] e ≐ h+h := rows.eqTrans (by ipra_ring)
  have gram := projection_gram J (hcatMat A B a m k) a st dim height src tests
  refine .andI (.andI int (.andI level gram)) (matEq_symm ?_)
  exact matEq_trans (matAdd_congr_matEq (first_coordinate dim src) (matMul_zero_left _ _ _ _))
    (matAdd_zero_right X p d)

#print axioms coordinate_cut

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
