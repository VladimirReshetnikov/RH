import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFrameBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension

/-! # Compare the identity and diagonal amounts at the ordinary query

The dimension estimate already contains the product of the label
bound and the target dimension. Drop the unused power of the base
and multiply by the source dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff windowWidth)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank halfGap)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open SpreadLinkFactors (numerator denominator)
open SpreadNeighborQuarter (Charts)

open SpreadLinkFilling (bessel)

theorem moment_space_of_supply (r : Request) (t : PTm 1) (c : Charts)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) (R m L B C : PTm 1) :
    let s := r.movingInputs
    let x := cutoffCoordinate
    let j := movingOrder t
    let f := fullCount s.leftModulus x
    let b := cofinalBase s x j
    let M := progressionModulus s.leftModulus s.twist x
    let width := windowWidth s x j
    let q := first s.twist M b width
    let p := second s.twist M b width
    let ρ := rank (nearRank x)
    let k := sourceRank x
    let step := dimensionStep s j c R m L B C
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶
      le (L*(bessel q p k f ρ B*m)) (R*(m*m)) := by
  intro s x j f b M width q p ρ k step
  have sync := clocks_of_supply r t hN
  have dim := dimension_of_clocks s j c R m L B C (query_modulus r) sync
  have guards := SpreadLinkFilling.guards _ _ _ _ _ _ _ sync.andE₁.andE₁
  have hb : [r.supplyGuard t] ⊢[PRAAx] le one b := le_trans (by ipra_le!) guards.andE₁
  have hm := guards.andE₂.andE₂.andE₁
  have places : fullCount (num 18480) x = f :=
    congrArg (fun a => fullCount a x) (query_modulus r).symm
  ipra_enter [geom,counts] with [dim,hb,hm]
  have measured := (dim.impE geom).impE counts
  have room := SpreadLinkRatio.room R m L _ b (q*p) _ k _ ρ B C _ _ _ hb hm measured
  unfold SpreadLinkLabels.space at room
  rw [places] at room
  have pos := pw_one_le hb (num 11*(k*f))
  have amount := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ pos)) room
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right m amount)

#print axioms moment_space_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
