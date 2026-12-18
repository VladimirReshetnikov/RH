import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExactRates

/-! # Computing the two signed scalar allowances

The logarithmic mesh for the account is fixed before choosing the
precision of the rational logarithm bounds. Use the absolute gamma
multiplier and the reciprocal of the available volume divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 11800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalLogarithmRate (rounded rounded_nonpositive under_refined strict_of_gap)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalLatticeSample (ratesFit)
open TerminalRateBudget (scale raw target)
open TerminalRateExactFees (Arch)
open TerminalRateMargin (gap)
open TerminalRateCeiling (top bottom)

variable {Γ : List (Fm PTm 1)}

def scalarQuote (a : Arch) (g V D K : PTm 1) : Arch :=
  { a with gamma := rounded (zabs (numeratorOf g)) (denominatorOf g) K D
           volume := rounded one V K D }

private theorem rounded_fits (K k : PTm 1) {x y D : PTm 1}
    (hx : Γ ⊢[PRAAx] le one x) (hy : Γ ⊢[PRAAx] le one y) (hd : Γ ⊢[PRAAx] le one D) :
    let A := scale D k
    let e := target k (rounded x y K D)
    Γ ⊢[PRAAx] lt (x * bottom A e) (top A e * y) := by
  intro A e
  have h := TerminalRateBudget.scale_positive D k hd
  have r := under_refined K hx hy hd h
  exact strict_of_gap h r (gap A (raw k (rounded x y K D)) h)

theorem quote_fits (a : Arch) (K k : PTm 1) {g V D : PTm 1}
    (hg : Γ ⊢[PRAAx] nonzero g) (hv : Γ ⊢[PRAAx] le one V) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ratesFit (rates (scalarQuote a g V D K) D k) g V := by
  have pos : Γ ⊢[PRAAx] le one (zabs (numeratorOf g)) := hg
  have gamma := rounded_fits K k pos (RationalArgmin.denominator_positive g) hd
  have vol := rounded_fits K k (le_refl one) hv hd
  exact .andI gamma (lt_congr (one_mul _) (.eqRefl _) vol)

theorem quote_volume (a : Arch) (g D K : PTm 1) {V : PTm 1} (hv : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] zle (scalarQuote a g V D K).volume (ZT.ofNat zero) :=
  rounded_nonpositive K D (le_refl one) hv

#print axioms quote_fits
#print axioms quote_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
