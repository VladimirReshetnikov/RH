import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeWeightSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderSums
import IPRADerivations.Core.WeightedRowSums

/-! # Summing the remaining principal term by place

The main term uses the same logarithm column as the class-one
smoothing identity. Keep the endpoint correction as a separate
unweighted sum over primes. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.WeightedFubini (weighted_linear transpose_rows_at)
open OrdinaryInvolutionQueryRule (Request)
open Products (fact)
open RationalLogarithmRate (primeWeight prime_upper_split)
open TerminalDeterminantProduct (principal principal_at)
open TerminalGainWeight (column mask)
open TerminalOriginalGainTranspose (aParameters a_at classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeGainSum (aBody)

variable {Γ : List (Fm PTm 1)}

theorem principal_fubini (z : SourceData) (w : PTm 2) (N y : PTm 1) :
    Γ ⊢[PRAAx] ap2 (sumF (principal z*w)) N y ≐ classOne z w N y := by
  apply transpose_rows_at aBody (aParameters z) w (principal z) z.conductor N y
  intro p x
  simp only [principal_at,a_at,SignedGammaWindowSelection.Grid.scalarAt]

variable (q : Request) (M B L N : PTm 1)

def placeAllowance :=
  let z := sampleSource q M
  let main := classOne z (column B L) N (var 0)
  let correction := ap2 (sumF (principal z*mask)) N (var 0)
  let rounding := ap2 (sumF (selectionRow q M*primeWeight B L)) N (var 0)
  orderScale q M*(z.rank*z.lifts*(B*main+fact L*correction) +
    (two*samplePower q*z.lifts+num 3)*rounding)

theorem place_allowance :
    Γ ⊢[PRAAx] ap2 (sumF (allowanceRow q M*primeWeight B L)) N (var 0) ≐
      placeAllowance q M B L N := by
  let z := sampleSource q M
  have split := prime_upper_split (Γ := Γ) (principal z) B L N
  have tr := principal_fubini (Γ := Γ) z (column B L) N (var 0)
  refine (weighted_linear (principal z) (selectionRow q M) (primeWeight B L)
    (orderScale q M) (z.rank*z.lifts) (two*samplePower q*z.lifts+num 3) N).eqTrans ?_
  exact congrMul (.eqRefl _) (congrAdd (congrMul (.eqRefl _)
    (split.eqTrans (congrAdd (congrMul (.eqRefl _) tr) (.eqRefl _)))) (.eqRefl _))

#print axioms principal_fubini
#print axioms place_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
