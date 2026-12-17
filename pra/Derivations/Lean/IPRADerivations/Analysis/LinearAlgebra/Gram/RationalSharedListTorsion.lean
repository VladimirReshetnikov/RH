import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListIndex
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSaturatedSpan

/-! # The original torsion factor in a retained pair of lists

Both shared families lie in the span of the first list. Its integral
left inverse makes the saturation of that span accessible before
projection, even though the given tail coefficients can be rational. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matNeg matEq_hcatMat matMul_vcat_left matEq_vcatMat
  matNeg_congr_matEq matMul_zero_left)
open RationalBorderedColumns (initial first_columns minorBlock initialIndex tailBlock hcat_direct)
open RationalCommonIndex (frameIndex)
open RationalFrameIndex (project_span_index)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B A C A' C' G p h d j k : PTm n}

theorem signed_apply (F Z d r h k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (signedColumns F d r) Z d r k)
      (matNeg (matMul F (vcatMat Z (zeroMat h k) r h k) d (r+h) k) d k) d k := by
  have cols := matEq_trans (matMul_vcat_left (Γ := Γ) (identityMat r) (zeroMat h r) Z r h r k)
    (matEq_vcatMat (matMul_id_left _ _ _) (matMul_zero_left _ _ _ _))
  refine matEq_trans (matMul_neg_left _ _ d r k) (matNeg_congr_matEq ?_)
  exact matEq_trans (matMul_congr_left Z _ _ _ (matEq_symm (first_columns F d r h)))
    (matEq_trans (matMul_assoc F (initial r h) Z d (r+h) r k) (matMul_congr_right F _ _ _ cols))

theorem shared_span (A' : PTm n)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k) :
    let r := j+k
    Γ ⊢[PRAAx] matEq (matMul (signedColumns F d r) (hcatMat (tailBlock A' j k) C r k k) d r (k+k))
      (sharedTails F B A A' d j k) d (k+k) := by
  intro r
  have eq := matEq_trans (signed_apply B (tailBlock A j k) d r h k)
    (matEq_trans (matNeg_congr_matEq tail) (matEq_symm (signed_apply F C d r h k)))
  exact matEq_trans (matMul_hcat_right _ _ _ d r k k)
    (matEq_trans (matEq_hcatMat (matEq_refl _ d k) (matEq_symm eq))
      (matEq_symm (hcat_direct _ _ _ _ d r r k k)))

theorem original_list_index (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (tailBlock A' j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (ig : Γ ⊢[PRAAx] integerRect G (j+k) d)
    (inv : Γ ⊢[PRAAx] matEq (matMul G (signedColumns F d (j+k)) (j+k) d (j+k))
      (identityMat (j+k)) (j+k) (j+k))
    (il : Γ ⊢[PRAAx] integerRect (signedLists F B d (j+k)) d (j+k+(j+k))) :
    let r := j+k
    let M := y.products F N h r d
    let Q := x.products B N h r d
    let L := signedLists F B d r
    let W := retainedLists F B A A' d j k
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock M j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Q j k h) j)) →
    (Γ ⊢[PRAAx] rank W d (j+j) ≐ j+j ⋏ frameIndex W d (j+j) ≐
      frameIndex L d (r+r) * (initialIndex M j k h * initialIndex Q j k h)) := by
  intro r M Q L W left right
  have idx := x.shared_list_index y N front back tail rev il left right
  have same := project_span_index il ig inv (shared_span A' tail)
  exact .andI idx.andE₁ (idx.andE₂.eqTrans (congrMul same (.eqRefl _)))

#print axioms signed_apply
#print axioms shared_span
#print axioms original_list_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
