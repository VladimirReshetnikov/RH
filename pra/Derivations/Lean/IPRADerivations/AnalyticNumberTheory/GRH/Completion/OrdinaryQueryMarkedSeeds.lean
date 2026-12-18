import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCanonicalPacket

/-! # Retaining tuples with at least one primitive place

Use the full space for each other place. This variant proves both
discarded-rank estimates and the resulting coefficient tests. Its
translation, moment and determinant requirements are separate. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open RationalIdempotentBasis renaming rank → matrixRank
open RationalIndependentColumns (rank_identity)
open RationalMatrixAlgebra (identityMat)
open RationalProjectedEnergy.Regular (covers tensorSeeds)
open RationalTranslatedRank (part full_part)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (marked markedData marked_budget)

variable (r : Request) (w : RegularWitness)

def markedProjector (p d : PTm 1) := part marked p d one (markedData p d)

def markedPlaces : PlacePair :=
  let a := querySpan r w.projection.span
  ⟨identityMat (Tuple.total a.q a.d one), markedProjector a.q a.d,
    identityMat (Tuple.total a.p a.d one), markedProjector a.p a.d⟩

def markedSeeds : SeedPair := (markedPlaces r w).seeds r w

theorem marked_coverage {p d : PTm 1}
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] Primes.prime p)
    (window : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      interval (cofinalBase r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)) p)
    (eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      d ≐ dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)) :
    let m := Tuple.total p d one
    let f := fullCount (num 18480) cutoffCoordinate
    let N := Tuple.total p d f
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] covers (seedScale r) N
      (matrixRank (tensorSeeds p d f (identityMat m) (markedProjector p d)) N) := by
  intro m f N
  have b := (bessel_level_of_supply r _ window.andE₁).andE₂
  have t := full_part hp.andE₁ (marked_budget hp b.andE₂.andE₁ b.andE₁ eq)
  exact coverage_of_bounds r hp window eq t.andE₁ (.inr (rank_identity m)) t.andE₂

theorem marked_local_ranks (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w (markedSeeds r w) := by
  let a := querySpan r w.projection.span
  let s := r.movingInputs
  let b := cofinalBase s cutoffCoordinate (movingOrder r.tailOrder)
  have link := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b a.q ⋏ interval b a.p :=
    link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (marked_coverage r link.andE₁.andE₁ win.andE₁ (add_comm _ _))
    (marked_coverage r link.andE₁.andE₂ win.andE₂ (add_comm _ _))

theorem marked_coefficients (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let a := withSeeds r w ((markedSeeds r w).extend (querySpan r w.projection.span))
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r a).projection.coefficients r.movingInputs
      (movingOrder r.tailOrder) :=
  coefficients_of_local_ranks r w _ hN (marked_local_ranks r w hN)

#print axioms marked_local_ranks
#print axioms marked_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
