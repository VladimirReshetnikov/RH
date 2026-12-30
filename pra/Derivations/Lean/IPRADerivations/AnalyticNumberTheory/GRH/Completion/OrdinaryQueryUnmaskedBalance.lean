import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDividedBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnmasked

/-! # An arithmetic test with the full principal sum

At equal rank and dimension D, the two coefficients of the principal sum
are 2 D³ times the lift count and 107 φ H³, both multiplied by the source
rank. The projector, pooled, level and cyclic contributions remain intact.
No cutoff predicate occurs in the principal sum. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RHEndpointUnit (cutoff)

variable (q : Request) (M : PTm 1)

def unmaskedBalance := pricedBalance q M (unmaskedPrice q M)

theorem unmasked_comparison (B L : PTm 1) :
    samplePriceComparison q (sampleSource q M).baseLogDen M B L (unmaskedPrice q M B L) :=
  fun {_Γ} guard _ paid => ranked_price_le_unmasked q M B L guard paid

theorem rh_of_unmasked_balance_at_cutoff
    (h : let s := (ordinary cutoff).actual cutoff cutoff
         ∀ (D : PRAModel) (x : D.V), Generated D x → dominates D x →
           ∃ M, le one M ∈ theory D x ∧ unmaskedBalance s M ∈ theory D x) :
    RHDerivable := by
  let s := (ordinary cutoff).actual cutoff cutoff
  exact rh_of_priced_balance_at_cutoff (unmaskedPrice s) (unmasked_comparison s) h

#print axioms unmasked_comparison
#print axioms rh_of_unmasked_balance_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
