import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryEnlargedClasses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInactiveSample
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

/-! # Restricting the local tests to nonsplit and denominator primes -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarOne)
open LeanProofs.IPRA.Analysis.RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_or_iff mem_neg_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open TerminalJoinNearBound (rankFraction)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open TerminalOriginalPrimeLoss (smallNonsplit)
open private small_bit from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {D : PRAModel} {x : D.V} (q : Request)

def sampleSupport (w : NormPair) (p : PTm 1) :=
  let z := principalData q q.tailOrder one
  (smallNonsplit z.twist p z.far ≐ one) ⋎
    dvd p (denominatorOf w.gram) ⋎ dvd p (denominatorOf w.lifts)

def enlargedCharge (e p : PTm 1) :=
  let H := enlargedClassNumber q
  projectorCharge q e p (val p H) (val p (twistInteger q)) (val p (H * levelGroup q q.tailOrder))

theorem sample_of_support (w : NormPair) (M d l : PTm 1) {p : PTm 1}
    (hp : prime p ∈ theory D x)
    (test : sampleSupport q w p ∈ theory D x → w.sampledValue q M d l p ∈ theory D x) :
    w.sampledValue q M d l p ∈ theory D x := by
  let z := principalData q q.tailOrder one
  have bit := of_derivation (M := D) (x := x) .nil (small_bit z.twist p z.far)
  rcases mem_or_iff.mp bit with off | on
  · by_cases hg : dvd p (denominatorOf w.gram) ∈ theory D x
    · exact test (Or.inr (Or.inl hg))
    by_cases hy : dvd p (denominatorOf w.lifts) ∈ theory D x
    · exact test (Or.inr (Or.inr hy))
    ipra_derive [hp,off,g := mem_neg_iff.mpr hg,y := mem_neg_iff.mpr hy]
    exact w.sampled_of_inactive q M d l hp off g y
  exact test (Or.inl on)

theorem represented_of_support (r v e g y M : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (hr : le one r ∈ theory D x) (rv : le r v ∈ theory D x)
    (rank : rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ theory D x)
    (he : le one e ∈ theory D x) (hm : le one M ∈ theory D x)
    (test : let w := clearingPair q r v e g y
            let z := principalData q q.tailOrder one
            ∀ p, prime p ∈ theory D x → sampleSupport q w p ∈ theory D x →
              w.sampledValue q M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p ∈ theory D x) :
    representedTests q r v e g y M D x := by
  refine ⟨hr,rv,rank,he,hm,?_⟩
  intro p hp
  exact ⟨_,_,_,enlarged_primeClasses q p hN,sample_of_support q _ _ _ _ hp (test p hp)⟩

/-- The local error uses only the place count, number of lifts and rank.
In particular the precision chosen from the lift disappears. -/
theorem clearing_error_eq (r v e g y : PTm 1) :
    (clearingPair q r v e g y).factors.error q =
      (clearingPair q r v e scalarOne scalarOne).factors.error q := by
  simp only [NormFactors.error,TerminalDeterminantProduct.ordinaryErrors,principalData,
    TerminalGainCofinalSource.data,NormPair.factors,clearingPair]

#print axioms clearing_error_eq
#print axioms sample_of_support
#print axioms represented_of_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
