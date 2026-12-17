import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRetractedIdentity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameIntegral

/-! # Bordered Jacobi identity with a computed integral complement

The joint kernel of the retraction and the pairing rows gives the
complement. Its columns pair trivially with the original frame, and
the determinant formula uses the section of the pairing rows alone. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (hcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBlockRank (unstack_zero)
open RationalBorderPairing (orthogonal_hcat_left)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (sectionOf)
open RationalIntegralSplitting (rest)
open RationalDivision (rationalEq_trans)
open RationalFrameIndex (removeColumns read_remove)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (sectionDet section_rank)
open RationalOrthogonalSplit (cross_symm)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C U R W P b k p q m e f w : PTm n}

theorem completed_jacobi (i : PTm n) (sj : Γ ⊢[PRAAx] symmetric J b)
    (sc : Γ ⊢[PRAAx] symmetric C q)
    (he : Γ ⊢[PRAAx] le one e) (hf : Γ ⊢[PRAAx] le one f) (hw : Γ ⊢[PRAAx] le one w)
    (size : Γ ⊢[PRAAx] k+k+p+m ≐ b)
    (iu : Γ ⊢[PRAAx] integerRect U b k) (ir : Γ ⊢[PRAAx] integerRect R k b)
    (ru : Γ ⊢[PRAAx] matEq (matMul R U k b k) (identityMat k) k k)
    (uu : Γ ⊢[PRAAx] matEq (metricGram J U b k) (zeroMat k k) k k)
    (uw : Γ ⊢[PRAAx] matEq (cross J U W b k p) (zeroMat k p) k p)
    (up : Γ ⊢[PRAAx] matEq (cross J U P b k q) (zeroMat k q) k q)
    (volume : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode e))
    (border : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w))
    (gram : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J C W P b p q) (p+q)))
      (natCode f)) :
    let a := k+k+p
    let W' := removeColumns W U R b p k
    let B := pairRows J (hcatMat U W' b k p) b (k+p)
    let V := rest (jointSection U R B b k (k+p)) (jointRows R B b k (k+p)) b a
    let D := determinant (reduced J C P V b q m) m
    (Γ ⊢[PRAAx] le one i) →
    (Γ ⊢[PRAAx] rationalEq (scalarAbs (sectionDet B (k+p) b)) (natCode i)) →
    (Γ ⊢[PRAAx] integerRect V b m ⋏
      matEq (cross J U V b k m) (zeroMat k m) k m ⋏
      matEq (cross J W V b p m) (zeroMat p m) p m ⋏
      pw i two*w*magnitude D ≐ f*e*denominatorOf D) := by
  intro a W' B V D pos hi
  have ort := matEq_trans (read_remove W R p uu) uw
  have bu := orthogonal_hcat_left J U W' U b k p k uu (cross_symm J U W' b k p sj ort)
  have full := section_rank (nonzero_of_abs pos hi)
  ipra_rcases joint_completion q (add_assoc k k p) size iu ir ru bu full as ⟨iv,bv,ib,il,inv⟩
  have stack := matEq_trans (matEq_symm (matMul_congr_left V _ _ _
    (pair_rows (Γ := Γ) J U W' b k p))) bv
  ipra_rcases unstack_zero stack as ⟨uv,proj⟩
  have wv := matEq_trans (matEq_symm (remove_left W R p uv)) proj
  let S := removeColumns (sectionOf B (k+p) b) U R b (k+p) k
  have pair := rationalEq_trans (abs_congr (determinant_congr_matEq _ _ _
    (read_remove (sectionOf B (k+p) b) R (k+p) bu))) hi
  exact .andI iv (.andI uv (.andI wv (retracted_identity S _ i sj sc he hf hw size ru uu uw up
    uv wv volume border gram ib il inv pair)))

#print axioms completed_jacobi

end LeanProofs.IPRA.Analysis.RationalBorderMetric
