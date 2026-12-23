import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantInactive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationModels
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Local stacks from a signed price and a valuation floor

On the inactive branch the only remaining tests are at denominator
primes and at primes where the adjusted charge is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff mem_neg_iff)
open RationalPrimeValuation (value value_nonnegative_of_integral)
open RationalSupMetric (denominatorOf)
open Primes (prime)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalStandardTail (valid)
open TerminalGainPrice (at_variable)
open private small_bit from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {M : PRAModel} {x : M.V} (z : SourceData) (Q h r N : PTm 1) (C : ZB)

def inactiveChecks (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω → (smallNonsplit z.twist p z.far ≐ zero) ∈ Ω →
    let a := C.val p (var 0) + ZT.ofNat (stackLevelCredit z h r p)
    (dvd p (denominatorOf Q) ∈ Ω ∨ zle (ZT.ofNat zero) a ∉ Ω) →
      zle (-value p Q) a ∈ Ω

theorem local_stacks_of_combined
    (ok : valid z (var 0) ∈ theory M x) (hL : le one z.lifts ∈ theory M x)
    (active : ∀ p : PTm 1, lt p N ∈ theory M x → prime p ∈ theory M x →
      (smallNonsplit z.twist p z.far ≐ one) ∈ theory M x →
      zle (ZT.ofNat two*(ZT.ofNat (h*r)*stackThreshold z p) - C.val p (var 0))
        (value p Q) ∈ theory M x)
    (other : inactiveChecks z Q h r N C (theory M x)) :
    localStacks z Q h r N (combinedRow z h r C) (theory M x) := by
  intro p hi hp
  have signs : ((smallNonsplit z.twist p z.far ≐ zero) ⋎
      (smallNonsplit z.twist p z.far ≐ one)) ∈ theory M x := by
    ipra_derive []
    exact small_bit _ _ _
  rcases mem_or_iff.mp signs with off | on
  · let a := C.val p (var 0) + ZT.ofNat (stackLevelCredit z h r p)
    have paid : zle (-value p Q) a ∈ theory M x := by
      by_cases den : dvd p (denominatorOf Q) ∈ theory M x
      · exact other p hi hp off (.inl den)
      by_cases good : zle (ZT.ofNat zero) a ∈ theory M x
      · have clean : neg (dvd p (denominatorOf Q)) ∈ theory M x := mem_neg_iff.mpr den
        ipra_derive [hp,good,clean]
        have lower := value_nonnegative_of_integral (q := Q) hp clean
        ipra_zle zsl good + zsl lower
      · exact other p hi hp off (.inr good)
    refine ⟨ZT.ofNat zero,ZT.ofNat zero,ZT.ofNat zero,value p Q,?_,?_⟩
    · ipra_derive []
      ipra_zle 0
    · ipra_derive [ok,hp,off,paid]
      exact inactive_stack_fee z h r C Q p ok hp off paid
  · refine ⟨stackThreshold z p,ZT.ofNat zero,ZT.ofNat zero,-C.val p (var 0),?_,?_⟩
    · ipra_derive [bound := active p hi hp on]
      ipra_zle zsl bound
    · simp only [valid,at_variable] at ok
      ipra_derive [ok,hL]
      ipra_rcases ok as ⟨_,_,_,_,_,hZ⟩
      exact combined_stack_fee z h r C p _ _ _ hL hZ (by ipra_zle 0)

#print axioms local_stacks_of_combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
