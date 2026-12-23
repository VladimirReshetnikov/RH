import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwistResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryValuationNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLiftStacks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartModels

/-! # Lift and height conditions at the ordinary cutoff

The supply guard, exact twist residue and field discriminant bounds
come from the ordinary query. The witness still has to provide the
finite pairings and their determinant costs, the inactive prime
tests, and the global size and height estimates for the same norm. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (activePairs inactiveChecks chartHeightTest principalChartCap
  chart_estimates_at_point local_stacks_of_lift_pairs)
open TerminalIndexCofinal (copiesAt)
open TerminalJoinNearBound (rankFraction)
open TerminalLocalHeight (Chart)
open TerminalSourceCredit (count)

def liftData (q : Request) (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  ∃ (B Q r v d T : PTm 1) (a : Chart),
    let z := principalData q q.tailOrder B
    let N := count z + succ (denominatorOf Q)
    le one B ∈ Ω ∧ le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r v ∈ Ω ∧
    rankFraction s cutoffCoordinate t r v ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le one a.power ∈ Ω ∧ le T (copiesAt s t B v d) ∈ Ω ∧
    nonzero Q ∈ Ω ∧ chartHeightTest s t B (fieldDiscriminant s) Q r v a ∈ Ω ∧
    a.index = TerminalIndexTable.table z a.power T ∧
    activePairs a z Q r N Ω ∧ inactiveChecks z Q a.clearing r N a.combined Ω

def liftNorms (y : PTm 1) : Prop :=
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    liftData ((ordinary y).actual cutoff y) (theory M x)

theorem valuation_of_lift_norms (y : PTm 1) (bound : liftNorms y) : valuationNorms y := by
  intro M x gen dom _
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have sources := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  have disc := of_derivation (ipra_uses [guard]) (field_of_supply q q.tailOrder hN)
  have large : le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate ∈ theory M x :=
    guard.2.2
  have div : dvd s.leftModulus (two*(s.twist+one)) ∈ theory M x := guard.2.1
  have prev : le (cutoffWithPrincipal s t) cutoffCoordinate ∈ theory M x := by
    ipra_derive [large]
    exact le_trans (le_add_right _ _) large
  have orig : dvd (num 18480) s.leftModulus ∈ theory M x := by
    change dvd (num 18480) q.movingInputs.leftModulus ∈ theory M x
    rw [query_modulus q]
    ipra_derive []
    exact dvd_refl _
  have res : (rem s.twist (num 18480) ≐ num 9239) ∈ theory M x :=
    of_derivation .nil (query_twist_residue q hN)
  obtain ⟨B,Q,r,v,d,T,a,hB,hd,hr,rv,fit,hm,hp,copy,nz,test,index,active,inactive⟩ :=
    bound M x gen dom
  have rows := local_stacks_of_lift_pairs gen a s cutoffCoordinate t B (fieldPrime s t)
    Q r _ sources.1 sources.2 prev hB orig div res active inactive
  refine ⟨B,Q,a.clearing,r,v,principalChartCap s t B (fieldDiscriminant s) Q r v a,?_⟩
  exact chart_estimates_at_point s t B (fieldDiscriminant s) Q r v a d T gen
    (query_modulus q) (query_right_modulus q) sources large div hB ⟨disc.1,disc.2.1⟩
    hd hr rv fit hm hp copy nz test index rows

theorem rh_of_lift_norms_at_cutoff (bound : liftNorms cutoff) : RHDerivable :=
  rh_of_valuation_norms_at_cutoff (valuation_of_lift_norms cutoff bound)

#print axioms valuation_of_lift_norms
#print axioms rh_of_lift_norms_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
