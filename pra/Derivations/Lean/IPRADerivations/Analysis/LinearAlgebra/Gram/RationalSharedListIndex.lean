import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListProjection

/-! # Index of the computed projection of a pair of isotropic lists

Only the original lists have to be integral. Their shared columns
determine the projection and the rational spanning coefficients.
Nonsingular leading minors prove independence after this projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (minorBlock initialIndex tailBlock recover_lists)
open RationalCommonIndex (frameIndex)
open RationalFrameIndex (projectAway project_kernel kill_basis split_basis)
open RationalImageIntersection (directSum)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B A C A' C' p h d j k : PTm n}

def projectedLists (F B A A' d j k : PTm n) :=
  let r := j+k
  projectAway (signedLists F B d r) (sharedTails F B A A' d j k) d (r+r) (k+k)

def retainedLists (F B A A' d j k : PTm n) :=
  let r := j+k
  matMul (projectedLists F B A A' d j k) (listSelection j k) d (r+r) (j+j)

theorem shared_list_index (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (tailBlock A' j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (il : Γ ⊢[PRAAx] integerRect (signedLists F B d (j+k)) d (j+k+(j+k))) :
    let r := j+k
    let M := y.products F N h r d
    let Q := x.products B N h r d
    let P := projectedLists F B A A' d j k
    let W := retainedLists F B A A' d j k
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock M j k h) j)) →
    (Γ ⊢[PRAAx] nonzero (determinant (minorBlock Q j k h) j)) →
    (Γ ⊢[PRAAx] rank W d (j+j) ≐ j+j ⋏ frameIndex W d (j+j) ≐
      frameIndex P d (r+r) * (initialIndex M j k h * initialIndex Q j k h)) := by
  intro r M Q P W left right
  let T := sharedTails F B A A' d j k
  have zero := kill_basis (x.shared_zero y N front back tail rev)
  have sat := split_basis (Γ := Γ) (.eqRefl (rank T d (k+k)))
  have proj := project_kernel (Γ := Γ) (matEq_refl (matMul (signedLists F B d r)
    (directSum (tailBlock A' j k) (tailBlock A j k) r r k k) d (r+r) (k+k)) d (k+k))
  exact x.retained_index y N front back sat.andE₁ sat.andE₂.andE₁ il zero left right (recover_lists proj)

#print axioms shared_list_index

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
