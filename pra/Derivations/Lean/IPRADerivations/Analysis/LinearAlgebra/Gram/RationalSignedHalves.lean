import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDirectPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLastSummand
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelColumns

/-! # Signed selections for two lists followed by two final blocks

Each selection takes one list with a sign change and the corresponding
final block without a sign change. Their images are mutually orthogonal
for the identity form, even when one block has width zero. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockPartitions (upper lower top bot block_rows)
open RationalBlockTriangular (zeroMat matNeg transpose_vcatMat transpose_identityMat
  transpose_zeroMat matEq_hcatMat)
open RationalBorderedColumns (initial)
open RationalImageIntersection (directSum directSum_zero directSum_inner)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matNeg)
open RationalMetricGraph (inclusion)
open private neg_product from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X Y j h : PTm n}

def signedHalf (A B j h : PTm n) :=
  directSum (matNeg A (j+j) j) B (j+j) (h+h) j h

def firstHalf (j h : PTm n) := signedHalf (initial j j) (initial h h) j h
def secondHalf (j h : PTm n) := signedHalf (inclusion j j) (inclusion h h) j h

theorem initial_transpose (j k : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (initial j k) (j+k) j) (upper j k) j (j+k) :=
  matEq_trans (transpose_vcatMat _ _ j k j)
    (matEq_hcatMat (transpose_identityMat j) (transpose_zeroMat k j))

theorem inclusion_transpose (j k : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (inclusion j k) (j+k) k) (lower j k) k (j+k) :=
  matEq_trans (transpose_vcatMat _ _ j k k)
    (matEq_hcatMat (transpose_zeroMat j k) (transpose_identityMat k))

theorem initial_inner (j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (initial j k) (j+k) j) (initial j k) j (j+k) j)
      (identityMat j) j j :=
  matEq_trans (matMul_congr_left _ _ _ _ (initial_transpose j k)) (top _ _ j k j)

theorem inclusion_inner (j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (inclusion j k) (j+k) k) (inclusion j k) k (j+k) k)
      (identityMat k) k k :=
  matEq_trans (matMul_congr_left _ _ _ _ (inclusion_transpose j k)) (bot _ _ j k k)

theorem initial_inclusion (j k : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (initial j k) (j+k) j) (inclusion j k) j (j+k) k)
      (zeroMat j k) j k :=
  matEq_trans (matMul_congr_left _ _ _ _ (initial_transpose j k)) (top _ _ j k k)

theorem signed_inner {U V : PTm n}
    (a : Γ ⊢[PRAAx] matEq (matMul (transpose A (j+j) j) X j (j+j) j) U j j)
    (b : Γ ⊢[PRAAx] matEq (matMul (transpose B (h+h) h) Y h (h+h) h) V h h) :
    let m := j+j+(h+h)
    Γ ⊢[PRAAx] matEq (matMul (transpose (signedHalf A B j h) m (j+h))
      (signedHalf X Y j h) (j+h) m (j+h)) (directSum U V j h j h) (j+h) (j+h) := by
  intro m
  have tr := matMul_congr_left (matNeg X (j+j) j) j (j+j) j (transpose_matNeg (Γ := Γ) A (j+j) j)
  exact directSum_inner (matEq_trans tr (matEq_trans (neg_product _ _ j _ j) a)) b

theorem signed_halves (j h : PTm n) :
    let m := j+j+(h+h)
    let r := j+h
    let X := firstHalf j h
    let Y := secondHalf j h
    Γ ⊢[PRAAx] matEq (matMul (transpose X m r) X r m r) (identityMat r) r r ⋏
      matEq (matMul (transpose Y m r) Y r m r) (identityMat r) r r ⋏
      matEq (matMul (transpose X m r) Y r m r) (zeroMat r r) r r := by
  intro m r X Y
  have unit := matEq_symm (matEq_trans (matEq_identityMat_blockDiag (Γ := Γ) j h)
    (block_rows _ _ j h))
  exact .andI (matEq_trans (signed_inner (initial_inner j j) (initial_inner h h)) unit)
    (.andI (matEq_trans (signed_inner (inclusion_inner j j) (inclusion_inner h h)) unit)
      (matEq_trans (signed_inner (initial_inclusion j j) (initial_inclusion h h))
        (directSum_zero j h j h)))

#print axioms signed_inner
#print axioms signed_halves

end LeanProofs.IPRA.Analysis.RationalBorderMetric
