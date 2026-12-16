import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScalarFrameBase
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameChoice

/-! # Test the middle projection in the original coordinates -/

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

open RationalStarAlgebraTraceForm (stdCol subst_stdCol blockMetric subst_blockMetric)
variable {K L X Y E u v h j z : PTm n}

open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq transpose_transpose)
variable {C A B T : PTm n}

open OrbitMap (restrictAction subst_restrictAction)
variable {U b p q J : PTm n}

open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

namespace OrbitMap

def stableMiddle (K X p b h : PTm n) :=
  let q := p+(b+p)
  respects K K (conjugateMap X (matMul (bodyIn p b) (midOut p b) q b q) q) q h

theorem split_of_stable (nz : Γ ⊢[PRAAx] nonzero (determinant X (p+(b+p))))
    (ok : Γ ⊢[PRAAx] stableMiddle K X p b h) :
    let L := transportedAction K X (p+(b+p)) h
    Γ ⊢[PRAAx] splitAction L (bodyScalar L p b h) p b h := by
  let q := p+(b+p)
  let L := transportedAction K X q h
  have e : Γ ⊢[PRAAx] scalarRetract L (bodyIn p b) (midOut p b) q b h :=
    .andI (mid_project _ _ _ p b b) (transport_commutes nz ok)
  exact .andI (retract_inclusion e) (retract_projection e)

#print axioms split_of_stable

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
