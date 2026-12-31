import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderEquivalence
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFactorMatrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelReduction

/-! # Comparing the moving order with its maximal enlargement

At all three level primes the explicit change of basis and its
inverse are locally integral. The same enlarged order works at
the three primes. -/

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (atLevel)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIntegralRepresentation (OrderProgram)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

variable (s : Inputs) (X t : PTm 1)

def movingOrder (d X : PTm 1) : OrderProgram :=
  let T := atLevel d X
  ⟨T.E,T.a,two*fullCount (num 18480) X,coefficient d⟩

def sameAtLevel (J : PTm 1) :=
  let O := movingOrder s.twist X
  O.sameAt (firstLevelPrime s X t) ⋏ O.sameAt (secondLevelPrime s X t) ⋏ O.sameAt (level s X t J)

theorem selected_overorder_closed (w J : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ certified s X t w J ⟶ sameAtLevel s X t J) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,cert]
  have m := selected_matrices s X t w J orig res cert
  unfold selectedMatrices at m
  ipra_rcases m as ⟨hp,hq,_,hn,_⟩
  have red := selected_reduction s X t w J orig res srcF cert
  dsimp only at red
  ipra_rcases red as ⟨ord,rp,rq,rn⟩
  let O := movingOrder s.twist X
  exact ipra_and [OrderProgram.same_of_reduced (s := O) ord hp rp,
    OrderProgram.same_of_reduced (s := O) ord hq rq, OrderProgram.same_of_reduced (s := O) ord hn rn]

#print axioms selected_overorder_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
