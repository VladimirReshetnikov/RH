import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkPortions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkMoments

/-! # Reduce the moment estimates to the eligible links and residuals

C is computed from the sums of eligible squares in the chosen
portion. Its numerator and the error allowance use separate scales. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixFamilies (squares squareData scaleOf decomposition piece_portions)
open RationalMatrixAverages (defectBody)
open RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Combinatorics.WeightedTests (portion)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem moments_of_pieces {U B X R Y Z f h : PTm 2}
    {G H A N m s K y r x w Q E d e z u P b a c I t : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hq : Γ ⊢[PRAAx] le one Q) (he : Γ ⊢[PRAAx] le one E)
    (split : Γ ⊢[PRAAx] decomposition B X R Y Z H s N K r x w Q E d e)
    (main : Γ ⊢[PRAAx] le (a*(P*portion Y f h N d z u)) (c*(Q*(N*(s*s)))))
    (mixed : Γ ⊢[PRAAx] le (pw b t*portion Z f h N e z u) (E*I))
    (cut : Γ ⊢[PRAAx] le (pw b (num 40)*portion squares f h N
      (squareData (defectBody U B) H s N (gapData G H A m s y r)) z u)
      (scaleOf (defectBody U B) H s N (gapData G H A m s y r)*I)) :
    Γ ⊢[PRAAx] linkMoments U B f h G H A N m s y r z u P b a c
      (portion Y f h N d z u) Q I t :=
  .andI hq (.andI main (.andI (piece_portions hs hp he split mixed) cut))

#print axioms moments_of_pieces

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
