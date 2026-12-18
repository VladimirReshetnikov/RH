import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantFactorsPrices

/-! Read the absolute value of the rational determinant itself.
The cap and its signed logarithmic price can both use the decoded
numerator and denominator, even after normalization or cancellation. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed exact_bound)
open RationalRepresentations (represents_self)
open RationalMonicSplitPlaceComparison (diagonal nonzeroEntries diagonal_determinant_valuation)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateCeiling (under)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem absolute_cap (q : PTm n) :
    Γ ⊢[PRAAx] bounded (embed q) (zabs (numeratorOf q)) (denominatorOf q) :=
  exact_bound (RationalArgmin.denominator_positive q) (represents_self q)

theorem absolute_under (q U V D : PTm n) (b : ZT n)
    (hq : Γ ⊢[PRAAx] nonzero q) (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (rate : Γ ⊢[PRAAx] under U V D b) :
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D b :=
  RationalLogarithmRate.rational_under q U V D b hq cap rate

theorem rational_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) (capProduct U m) (capProduct V m) ⋏
      under (capProduct U m) (capProduct V m) D (b.sum m y) := by
  intro Q
  exact .andI (diagonal_determinant_valuation two q m PhiLower.prime_two hs).andE₁
    (.andI (determinant_cap _ _ _ _ caps) (under_of_factors _ _ _ _ _ _ hd rates))

theorem absolute_of_factor_prices (b : ZB) (q U V y m D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] nonzeroEntries q m)
    (caps : Γ ⊢[PRAAx] factorCaps q U V m) (rates : Γ ⊢[PRAAx] factorPrices b U V y D m) :
    let Q := determinant (diagonal q m) m
    let X := zabs (numeratorOf Q)
    let Y := denominatorOf Q
    Γ ⊢[PRAAx] nonzero Q ⋏ bounded (embed Q) X Y ⋏ under X Y D (b.sum m y) := by
  intro Q X Y
  have h := rational_of_factor_prices _ _ _ _ _ _ _ hd hs caps rates
  exact .andI h.andE₁ (.andI (absolute_cap Q)
    (absolute_under _ _ _ _ _ h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂))

#print axioms absolute_cap
#print axioms absolute_under
#print axioms rational_of_factor_prices
#print axioms absolute_of_factor_prices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
