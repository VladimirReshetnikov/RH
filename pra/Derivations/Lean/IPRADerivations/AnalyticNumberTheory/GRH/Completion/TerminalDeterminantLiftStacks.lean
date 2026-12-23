import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantLiftPairing

/-! # Local determinant bounds from prime-specific lift data

Choose the route once per active prime, before the two matrix indices
and all summation and lift indices. Both transformations may depend
on this prime. The chart, norm and source stay fixed for the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory Generated)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open TerminalGainCofinalSource (LiftRoute activeData data)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)

variable {M : PRAModel} {x : M.V}

def activePairs (a : Chart) (z : SourceData) (Q r N : PTm 1) (Ω : Set (Fm PTm 1)) :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω → (smallNonsplit z.twist p z.far ≐ one) ∈ Ω →
    ∀ route : LiftRoute, route ≠ .auxiliary → route.applies z p ∈ Ω →
      ∃ D J V m : PTm 1, chartCost a p Q D J V m (ZT.ofNat (a.clearing*r)*stackThreshold z p) ∈ Ω ∧
        liftPairs Ω z p (a.clearing*r) D J V m route

theorem local_stacks_of_lift_pairs (gen : Generated M x) (a : Chart) (s : Inputs)
    (u t B P Q r N : PTm 1)
    (srcF : source s.leftModulus s.twist ∈ theory M x)
    (srcG : source s.rightModulus s.twist ∈ theory M x)
    (large : le (cutoffWithPrincipal s t) u ∈ theory M x)
    (hB : le one B ∈ theory M x)
    (orig : dvd (num 18480) s.leftModulus ∈ theory M x)
    (step : dvd s.leftModulus (two*(s.twist+one)) ∈ theory M x)
    (res : (rem s.twist (num 18480) ≐ num 9239) ∈ theory M x) :
    let z := data s u t B P
    activePairs a z Q r N (theory M x) →
    inactiveChecks z Q a.clearing r N a.combined (theory M x) →
    localStacks z Q a.clearing r N (combinedRow z a.clearing r a.combined) (theory M x) := by
  intro z active inactive
  have places : le (cutoffWithPlaces s t) u ∈ theory M x := by
    ipra_derive [large]
    exact le_trans (le_add_right _ _) large
  refine local_stacks_of_chart_pairings a s u t B P Q r N srcF srcG places hB ?_ inactive
  intro p hi hp on
  have cfg : activeData s u t B P p ∈ theory M x := ⟨srcF,srcG,large,hB,orig,step,res,on⟩
  obtain ⟨route,main,mode⟩ := LiftRoute.choose s u t B P p cfg
  obtain ⟨D,J,V,m,cost,rows⟩ := active p hi hp on route main mode
  exact ⟨D,J,V,m,chart_pair_of_lifts gen a s u t B P p Q (a.clearing*r) D J V m route cfg mode cost rows⟩

#print axioms local_stacks_of_lift_pairs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
