import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairLocatedSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLocations

/-! # Supply the two selection proofs from verified matrix tables -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open Slots (space threshold normData)
open RationalMatrixFamilies
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projection_of_locations {S : Fibers.Reference} {a c : PairData}
    {p back p' back' tag X C E C' E' L : PTm 2}
    {H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V' : PTm n}
    (data : Γ ⊢[PRAAx] locations S a c p back p' back' tag X C E C' E' L
      H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V')
    (low : Γ ⊢[PRAAx] a.verified X H s J (T*D) (pw b (k*f)) u w)
    (high : Γ ⊢[PRAAx] c.verified X H s J' (T*D) (pw b (k*f)) u' w) :
    Γ ⊢[PRAAx] projectionData S a c p back p' back' tag X C E C' E' L
      H N s b K k q r ρ f d z z' R x B l w M Y T D W J u V J' u' V' := by
  unfold locations at data
  ipra_rcases data as ⟨ht,labels,moments,⟨proj,cover,paths⟩,proj',cover',paths'⟩
  have first := PairData.select_routes K low paths (unlisted_bound _ _)
  have second := PairData.select_routes K high paths' (threshold_bound _ _ _ _ _)
  exact .andI ht (.andI labels (.andI moments (.andI (.andI proj (.andI cover first))
    (.andI proj' (.andI cover' second)))))

#print axioms projection_of_locations

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
