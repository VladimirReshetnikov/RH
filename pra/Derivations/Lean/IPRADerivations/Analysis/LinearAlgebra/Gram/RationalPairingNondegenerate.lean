import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingImage

/-! # Nondegeneracy on complements of the equalizer

The columns X span modulo agreement of U and V. This is witnessed
by C such that U and V agree on the residual I − X C. The columns
Y are independent modulo agreement, witnessed by a left inverse
of (U − V) Y. These two facts suffice for the pairing to be nonsingular. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub subst_matSub)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V X C Y L W a b m : PTm n}

def spansModulo (U V X C a b m : PTm n) :=
  let K := matSub (identityMat b) (matMul X C b m b) b b
  matEq (matMul U K a b b) (matMul V K a b b) a b

def independentModulo (U V Y L a b m : PTm n) :=
  matEq (matMul L (matMul (matSub U V a b) Y a b m) m a m) (identityMat m) m m

ipra_subst spansModulo [subst_matEq,subst_matMul,subst_identityMat,subst_matSub]
ipra_subst independentModulo [subst_matEq,subst_matMul,subst_identityMat,subst_matSub]

theorem difference_nondegenerate
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U a b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V a b) H b b)
    (hw : Γ ⊢[PRAAx] matEq (matMul U W a b m) (matMul V Y a b m) a m)
    (span : Γ ⊢[PRAAx] spansModulo U V X C a b m)
    (ind : Γ ⊢[PRAAx] independentModulo U V Y L a b m) :
    Γ ⊢[PRAAx] nonzero (determinant (pairing H X (matSub Y W b m) b m) m) := by
  let D := matSub Y W b m
  have left := difference_left_inverse L hw ind
  have orth := equalizer_orthogonal _ b hu hv hw span
  exact retraction_nonzero H X C D _ b m sh ph left (pairing_retraction H X C D b m orth)

#print axioms difference_nondegenerate

end LeanProofs.IPRA.Analysis.RationalMetricPairing
