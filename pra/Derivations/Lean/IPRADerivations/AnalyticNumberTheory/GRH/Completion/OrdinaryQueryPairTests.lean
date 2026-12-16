import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCommonBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairCofinal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReferenceOrbit

/-! # Use a shared reference moment at the ordinary RH query

The cofinal cutoff and the chosen prime windows pay the numerical
costs. The geometric inputs include the table of reference moments,
the two projections, the individual matrix bounds and the remaining
first, cutoff and open diagonal estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (space transports adjointOn)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadLinkFilling (bessel range)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

open LeanProofs.IPRA.Analysis.RationalMatrixFamilies (PairData byOutput groupData)

theorem orbit_from_projections (r : Request) (t : PTm 1) (c : Charts)
    (S : Fibers.Reference) (err diag : PairData)
    (C E C' E' L P U inv Q tag X₀ π back π' back' : PTm 2)
    (G H A N m s v y u K x h J z z' B l w₀ M₀ Y R classes J₁ u₁ V₁ J₂ u₂ V₂ : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let σ := r.movingInputs
    let X := cutoffCoordinate
    let j := movingOrder t
    let b := cofinalBase σ X j
    let M := progressionModulus σ.leftModulus σ.twist X
    let W := windowWidth σ X j
    let q := first σ.twist M b W
    let p := second σ.twist M b W
    let f := fullCount (num 18480) X
    let ρ := rank (nearRank X)
    let k := sourceRank X
    let d := k+(two*ρ+one)
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let Z := pw (q*p) f*J₀
    let F := byOutput tag X₀
    let w := groupData B s l w₀
    let T := OrbitTests.programs C E U F Q G H A N m s b y K w k q ρ f d z Z x
    let a := space q d z
    let step := dimensionStep σ j c N s v D J
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      OrbitTests.remaining C E U F Q G H A N m s v b y K w k q ρ f d z Z x (J₀*s) ⟶
      OrbitTests.projectedTests S err diag π back π' back' tag X₀ C E C' E' Q
        H N s v b K k q p ρ f d z z' Z x (J₀*s) B l w₀ M₀ Y R classes
        (pw (fieldPrime σ j) (k*f)) J₁ u₁ V₁ J₂ u₂ V₂ ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ k d D J₀ Z F w T a step
  have hk := SpreadPairCofinal.capacity σ X j (r.supply_large t)
  have bounds : [r.supplyGuard t] ⊢[PRAAx] range b q p (fieldPrime σ j) k f ρ := by
    unfold f
    rw [← query_modulus r]
    exact (clocks_of_supply r t hN).andE₁.andE₁
  have guards := SpreadLinkFilling.guards _ _ _ _ _ _ _ bounds
  have hb : [r.supplyGuard t] ⊢[PRAAx] le two b := le_trans (by ipra_le!) guards.andE₁
  have hq := le_trans Common.one_le_two (fields_of_supply r t hN).andE₁.andE₁
  have hM : [r.supplyGuard t] ⊢[PRAAx] le (b*b) (q*p) :=
    le_trans (by ipra_pow_le with [hb]) guards.andE₂.andE₂.andE₁
  have test := orbit_from_common r t c C E C' E' L P U inv F Q G H A N m s v y u K w x h J z z' hN
  ipra_enter [geom,counts,order,hs,hp,left,right,adj,other,pairs] with [test,hk,bounds,hb,hq,hM]
  have start := (((test.impE geom).impE counts).impE order).impE hs
  have last := (((start.impE hp).impE left).impE right).impE adj
  exact last.impE (OrbitTests.common_of_projections hb bounds.andE₂.andE₁ hk
    bounds.andE₂.andE₂.andE₂.andE₁ hq hM hs hp other pairs)

#print axioms orbit_from_projections

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
