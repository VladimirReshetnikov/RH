import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianInitialCoefficientBound
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusSyntax
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! # A common precision for finite polynomial means

A polynomial of degree d has d+1 entries, each bounded by the same
initial coefficient bound. The binary length of their total budget
gives the additional precision for each moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianInitialCoefficientBound (coefficient_bound initialBound)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Analysis.GaussianCauchyCoefficientPrecision

theorem coefficient_norm (C d i : PTm n) :
    Γ ⊢[PRAAx] bounded (coefficient C d i) (initialBound C (succ d)) one :=
  GaussianMonicResidualRadius.bounded_of_l1 _ _
    (coefficient_bound C (succ d) (monus d i) (Order.lt_succ_of_le (Common.monus_le_self d i)))

end Analysis.GaussianCauchyCoefficientPrecision

namespace AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialError

def coefficientBudget (C d : PTm n) : PTm n := succ d*initialBound C (succ d)
ipra_subst coefficientBudget

/-- Pay the coefficient magnitudes and the number of evaluated degrees
at one common orbit precision. -/
def precision (C d k : PTm n) : PTm n := k+binaryLength (coefficientBudget C d)
ipra_subst precision

end AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialError

namespace AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialError

def depth (d : PTm n) : PTm n := binaryLength (succ d)
ipra_subst depth

end AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialError

end LeanProofs.IPRA
