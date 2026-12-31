import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRankCovers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftNormGap
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCayleyFactors

/-! # Local Cayley factors for the chosen group of the ordinary query

Use the same two primes, dimension and number of places as the
matrix orbit. The orbit writes the source block first. This changes
the order of the summands in the dimension identity. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 70000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames (factorBounds subst_factorBounds slotFactors slot_factors)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank auxiliary_rank_prime)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalLiftLevel (selected_prime_gap ordinary_bounds selected_factors)

namespace PrincipalSlots

def first := firstLevelPrime rankRequest.movingInputs cutoffCoordinate (movingOrder rankRequest.tailOrder)
def second := secondLevelPrime rankRequest.movingInputs cutoffCoordinate (movingOrder rankRequest.tailOrder)
def width := sourceRank cutoffCoordinate + (two*rank (nearRank cutoffCoordinate)+one)
def places := fullCount (num 18480) cutoffCoordinate

theorem parameters :
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx]
      factorBounds first second width ⋏ lt first second ⋏ width ≐ auxiliaryRank cutoffCoordinate := by
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  let X := cutoffCoordinate
  let r := auxiliaryRank X
  let j := movingOrder t
  let J := fieldDiscriminant s
  let Δ := [q.supplyGuard t]
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have orig : Δ ⊢[PRAAx] q.movingInputs.leftModulus ≐ num 18480 := by
    rw [query_modulus q]
    exact .eqRefl _
  have src := q.supply_sources t
  have cert := prime_of_supply q t one hN
  have primes := selected_factors s X j one J (query_twist_residue q hN).wk cert
  have gap := selected_prime_gap s X j one J orig src.andE₁ src.andE₂
    (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂) cert
  ipra_rcases ordinary_bounds s X j zero orig src.andE₁ src.andE₂
    (le_trans (le_add_right _ _) Prf.hyp0.andE₂.andE₂) (zero_le _) as ⟨hx,_,hc,_,_⟩
  have dim : Δ ⊢[PRAAx] width ≐ r :=
    (add_comm _ _).eqTrans (SpreadSplit.Bessel.dimension_auxiliary X (le_trans (by ipra_le!) hx))
  have pos := (auxiliary_rank_prime X (le_trans (by ipra_le!) hx)).andE₁
  have hf := Common.one_le_mul two places Common.one_le_two (AnalyticNumberTheory.Order.phi_positive hc)
  have big := le_congr (Common.mul_one_right r) (.eqRefl _) (mul_le_mul_left r hf)
  have room : Δ ⊢[PRAAx] lt (two*width+one) (two*(r*(two*places))+num 4) := by
    ipra_le! with [dim,big]
  refine .andI ?_ (.andI primes.andE₂.andE₂.andE₁ dim)
  exact ipra_and [primes.andE₁,primes.andE₂.andE₁,
    le_congr (.eqRefl _) dim.eqSymm (le_trans Common.one_le_two pos),
    lt_of_lt_of_le room gap.andE₁,lt_of_lt_of_le room gap.andE₂]

theorem bounds :
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx] factorBounds first second width :=
  parameters.andE₁

end PrincipalSlots

open PrincipalSlots (first second width places)

variable {M : PRAModel} {z : M.V} {x i j : PTm 1}

theorem dominatesAt.principal_parameters (hi : dominatesAt M z x) :
    factorBounds (inst1 first x) (inst1 second x) (inst1 width x) ∈ theory M z ∧
    lt (inst1 first x) (inst1 second x) ∈ theory M z ∧
    (inst1 width x ≐ auxiliaryRank (inst1 cutoffCoordinate x)) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  simpa only [inst1,Fm.subst_and,subst_factorBounds,subst_lt,Fm.subst_eq,auxiliaryRank,
    BertrandRank.subst_primeRank,mem_and_iff] using
    of_derivation (ipra_uses [supply]) (PrincipalSlots.parameters.subst ![x])

theorem dominatesAt.cayley_slots
    (hi : dominatesAt M z x)
    (hg : lt i (total (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x)) ∈ theory M z)
    (hj : lt j (inst1 places x) ∈ theory M z) :
    slotFactors (inst1 first x) (inst1 second x) (inst1 width x) (inst1 places x) i j ∈ theory M z := by
  have b := hi.principal_parameters.1
  ipra_derive [b,hg,hj]
  exact slot_factors b hg hj

#print axioms PrincipalSlots.parameters
#print axioms PrincipalSlots.bounds
#print axioms dominatesAt.principal_parameters
#print axioms dominatesAt.cayley_slots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
