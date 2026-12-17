import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyCutoff
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPairBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLocations

/-! # Test the compression error separately at each unlisted output -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Listing (unlisted data)
open RationalMatrixFamilies
open RationalMatrixAverages (defectBody)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U F L : PTm 2} {G H A N m s K y w R x b I D : PTm n}

def pointwiseDefect (U F L : PTm 2) (G H A N m s K y w R x D I : PTm n) :=
  pointwise (defectBody U (pieceSum F)) (unlisted L) H s N
    (gapData G H A m s y (sumData s K w)) (data R N x) D I

theorem cutoff_of_pointwise (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hd : Γ ⊢[PRAAx] le one D) (count : Γ ⊢[PRAAx] le (pw b (num 40)*N) D)
    (bound : Γ ⊢[PRAAx] pointwiseDefect U F L G H A N m s K y w R x D I) :
    Γ ⊢[PRAAx] cutoffBound U F L G H A N m s K y w R x b I :=
  family_cutoff hs hp hd count (unlisted_bound L _) bound

#print axioms cutoff_of_pointwise

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
