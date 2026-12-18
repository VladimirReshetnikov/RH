import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySeeds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank

/-! # Two single-prime rank bounds for the ordinary coefficient tests

The rank test at either prime uses only the seed matrix on that
one group. Tensoring with the identity at the other prime supplies
the full seed family in the order used by the regular action. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open RationalIndependentColumns (selectedRank)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalProjectedEnergy.Regular (Span liftLeft liftRight fractionAtLeast fraction_left
  fraction_right subst_orbit)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field tuple_total subst_survivors)
open SpreadSplit.Bessel (goodMass)

variable (r : Request) (w : RegularWitness) (v : SeedPair)

def SeedPair.extend (v : SeedPair) (e : Span 1) : SeedPair where
  W := liftLeft e.q e.p e.d e.f v.W v.j
  j := v.j * Tuple.total e.p e.d e.f
  Y := liftRight e.q e.p e.d e.f v.Y v.k
  k := Tuple.total e.q e.d e.f * v.k

def localMass (p : PTm 1) :=
  let x := cutoffCoordinate
  goodMass p (rank (nearRank x)) (sourceRank x) (fullCount (num 18480) x) (rootModulus r.movingInputs x)

def localRanks :=
  let e := querySpan r w.projection.span
  let A := Tuple.total e.q e.d e.f
  let B := Tuple.total e.p e.d e.f
  le (localMass r e.q) (selectedRank (identityMat A) v.W A v.j) ⋏
    le (localMass r e.p) (selectedRank (identityMat B) v.Y B v.k)

theorem query_fields (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] field e.q e.d ⋏ field e.p e.d := by
  intro e
  have link := link_with_fields r r.tailOrder (piStep r.movingInputs) (rootScale r.movingInputs) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have lo := link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.andE₁
  have hd := (bessel_level_of_supply r r.tailOrder lo).andE₂.andE₂.andE₁
  have pos : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one e.d :=
    le_congr (.eqRefl _) (add_comm _ _) (le_trans Common.one_le_two hd)
  have h := link.andE₁
  exact .andI (.andI h.andE₁.andE₁ (.andI pos h.andE₁))
    (.andI h.andE₂.andE₁ (.andI pos h.andE₂))

theorem retained_of_fraction {Γ : List (Fm PTm 1)} {p q ℓ W j d : PTm 1}
    (hp : Γ ⊢[PRAAx] field p d)
    (eq : Γ ⊢[PRAAx] d ≐ dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate))
    (h : Γ ⊢[PRAAx] fractionAtLeast q ℓ d (fullCount (num 18480) cutoffCoordinate) W j
      (localMass r p) (Tuple.total p d (fullCount (num 18480) cutoffCoordinate))) :
    Γ ⊢[PRAAx] retainedRank r p q ℓ W j := by
  dsimp only [retainedRank]
  ipra_rw [← eq, ← tuple_total _ hp] using [Simultaneous.subst_total,Simultaneous.subst_args,
    subst_survivors,subst_identityMat,selectedRank,RationalOrthogonalBasis.subst_absorbRank,subst_orbit]
  exact h

theorem seedRanks_of_local (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] seedRanks r w (v.extend (querySpan r w.projection.span)) := by
  have fld := query_fields r w hN
  have hq := fld.andE₁.andE₁
  have hp := fld.andE₂.andE₁
  exact .andI (retained_of_fraction r fld.andE₁ (add_comm _ _) (fraction_left hq hp h.andE₁))
    (retained_of_fraction r fld.andE₂ (add_comm _ _) (fraction_right hq hp h.andE₂))

theorem coefficients_of_local_ranks (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v) :
    let a := withSeeds r w (v.extend (querySpan r w.projection.span))
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r a).projection.coefficients r.movingInputs
      (OrdinaryInvolutionQueryRule.Request.movingOrder r.tailOrder) :=
  coefficients_of_ranks r w _ hN (seedRanks_of_local r w v hN h)

#print axioms query_fields
#print axioms seedRanks_of_local
#print axioms coefficients_of_local_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
