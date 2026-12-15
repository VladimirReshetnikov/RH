import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionCeilingHeight
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! Compare a positive rational rate with a computed exponential
ceiling using an upper bound for its logarithm. The exponent can
have either sign. The last comparison is exact integer arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (cross_refl cross_symm)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedRealOrderTransport (precision upperSlack remove_upper_slack transport)
open GaussianPositiveRationalLogarithm (logF data source radius fraction scalar_represents)
open GaussianSignedRealExponentialOrder (expF)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper upper_congr upper_two_errors_same order_of_upper_zero)
open TerminalCompletionCeilingHeight (ceilingClock ceiling_clock_paid)
open TerminalCompletionCeilingLogarithm (capRadius paid_ceiling_logarithm_order)
open TerminalCrossCeiling (numerator denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "expData" => GaussianRealExponentialPositiveRepresentative.originalData

abbrev top (D : PTm n) (a : ZT n) : PTm n := RationalLogarithmRate.top D a
abbrev bottom (D : PTm n) (a : ZT n) : PTm n := RationalLogarithmRate.bottom D a
abbrev under (A B D : PTm n) (a : ZT n) : Fm PTm n := RationalLogarithmRate.under A B D a

theorem paid (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (top D a) (bottom D a) D (a+ZT.ofNat one) :=
  RationalLogarithmRate.paid D a hD

theorem ceiling (D : PTm n) (a : ZT n) :
    Γ ⊢[PRAAx] realOrder expF constantF (expData (normalize a D))
      (fraction (top D a) (bottom D a)) :=
  RationalLogarithmRate.ceiling D a

theorem below (A B D : PTm n) (a : ZT n) (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] realOrder constantF expF (fraction A B) (expData (normalize a D)) :=
  RationalLogarithmRate.below A B D a h

theorem exact_fraction (A B C E : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] realOrder constantF constantF (fraction A B) (fraction C E)) :
    Γ ⊢[PRAAx] le (A*E) (C*B) :=
  RationalLogarithmRate.exact_fraction A B C E hb he h

theorem fits (A B D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] under A B D a) :
    Γ ⊢[PRAAx] le (A*bottom D a) (top D a*B) :=
  RationalLogarithmRate.fits A B D a hD h

#print axioms paid
#print axioms fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCeiling
