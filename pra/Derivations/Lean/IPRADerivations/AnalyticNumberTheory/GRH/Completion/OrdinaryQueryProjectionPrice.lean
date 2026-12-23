import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeAllowances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantPriceRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCubicDigits
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeValuationCopies

/-! # Pay the projection row with one positive integer

The valuation row of a positive integer of controlled binary size
satisfies the weighted projection test. The integer must also cover
the local deficits, which is a separate condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Products (fact)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open SignedPrimeHeight (Scale total valuationRow valuation_dyadic)
open TerminalDeterminantProduct (principal_range valuationClearing)
open TerminalGainWeight (column)
open TerminalRateHeckeBudget (digits digits_le_upper)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def projectorSize (d : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let B := w.factors.precision q
  let S := w.factors.scale q
  le one d ⋏ le d (pw two (S.c*digits s cutoffCoordinate t B (fieldPrime s t)))

private theorem price_at (S : Scale) (d Z γ M L : PTm 1)
    (hw : S.w = column M L)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*S.N) L)
    (fit : Γ ⊢[PRAAx] le one d ⋏ le d (pw two (S.c*Z)))
    (paid : Γ ⊢[PRAAx] le (S.U*fact L*Z) γ) :
    Γ ⊢[PRAAx] zle (ZT.ofNat S.U*total S (valuationRow d)) (ZT.ofNat (S.c*γ)) := by
  have cost := valuation_dyadic S d (S.c*Z) hw hm hl fit.andE₁ fit.andE₂
  ipra_zle 𝔞 S.U*zsl cost + 𝔞 S.c*sl paid

theorem projection_of_size (d : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (fit : Γ ⊢[PRAAx] w.projectorSize q d) :
    Γ ⊢[PRAAx] w.projectionTest q (valuationRow d) := by
  let F := w.factors
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  let B := F.precision q
  let S := F.scale q
  let z := principalData q q.tailOrder B
  let Q := scalarPower F.normalized F.power
  let h := F.degree*F.power
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have bounds := principal_range s t B (fieldDiscriminant s) (valuationClearing z h) h F.rank
    (TerminalDeterminantProduct.valuationRow z Q h F.rank) (succ (denominatorOf Q))
    src.andE₁ src.andE₂ large
  have digitsFit := digits_le_upper s x t B (fieldPrime s t) (S.U*S.F) (query_right_modulus q)
    src.andE₁ src.andE₂ large (Common.one_le_succ _)
  exact price_at S d (digits s x t B (fieldPrime s t)) (w.upperBudget q)
    (F.price q).mesh (F.price q).horizon rfl bounds.andE₁ bounds.andE₂ fit digitsFit

#print axioms projection_of_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
