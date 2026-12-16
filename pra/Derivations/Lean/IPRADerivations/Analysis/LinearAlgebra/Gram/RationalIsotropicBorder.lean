import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsotropicMinor

/-! # A scalar border and an isotropic minor

Use two orthonormal coordinate families to read the off-diagonal
minor. Its scaled absolute determinant supplies the full bordered
determinant needed for the index estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq)
open RationalBlockTriangular (zeroMat)
open RationalBorderScale (border border_symmetric border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricPairing (pairing)
open RationalOrthogonalBasis (symmetric_congr_matEq)
open RationalPairedBlocks (isotropic_minor)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfMinor (G X Y b u N r d : PTm n) :=
  u+u ≐ b ⋏
  matEq (matMul (transpose X b u) X u b u) (identityMat u) u u ⋏
  matEq (matMul (transpose Y b u) Y u b u) (identityMat u) u u ⋏
  matEq (matMul (transpose X b u) Y u b u) (zeroMat u u) u u ⋏
  matEq (metricGram G X b u) (zeroMat u u) u u ⋏
  rationalEq (scalarAbs (determinant (pairing G X Y b u) u)) (natCode (pw N r*d))

theorem isotropic_bound (J W P A V L R X Y b p q m d N r u i t : PTm n)
    (sj : Γ ⊢[PRAAx] symmetric J b)
    (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] q ≐ two*r)
    (size : Γ ⊢[PRAAx] p+q+m ≐ b+q)
    (iw : Γ ⊢[PRAAx] integerMatrix (uncorrected A V b p q m) (b+q))
    (il : Γ ⊢[PRAAx] integerMatrix L (b+q))
    (inv : Γ ⊢[PRAAx] matEq (matMul (uncorrected A V b p q m) L (b+q) (p+q+m) (b+q))
      (identityMat (b+q)) (b+q) (b+q))
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode one))
    (orth : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m)
    (hi : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J W A b p) p)) (natCode i))
    (half : Γ ⊢[PRAAx] halfMinor (bordered J (border N q) W P b p q) X Y (p+q) u N r d)
    (hr : Γ ⊢[PRAAx] matEq (reduced J (border N q) P V b q m) R m m)
    (ht : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (determinant R m)) (pw d two*denominatorOf (determinant R m)) := by
  have sc := border_symmetric (Γ := Γ) N q
  have sym := symmetric_congr_matEq (border_gram J _ W P b p q)
    (metricGram_symmetric _ _ _ _ (symmetric_block J _ b q sj sc))
  unfold halfMinor at half
  ipra_rcases half as ⟨width,xx,yy,xy,hx,hminor⟩
  have hg := isotropic_minor _ X Y (p+q) u N r d q sym width xx yy xy hx hminor dim
  exact border_bound J _ W P A V L R b p q m d _ i t sj sc hd (pw_one_le hn q)
    size iw il inv unit (border_abs N q) orth hi hg hr ht

#print axioms isotropic_bound

end LeanProofs.IPRA.Analysis.RationalBorderMetric
