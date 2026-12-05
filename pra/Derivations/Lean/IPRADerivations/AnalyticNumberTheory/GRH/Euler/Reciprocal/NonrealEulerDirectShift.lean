import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerApproximateCenterPayment

/-! The approximate three-factor Euler inequality needs the integer
shift denominator to exceed a fourth-power error budget. Its immediate
successor suffices and gives a wider certified neighborhood. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerDirectShift

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (qone)
open NonrealEulerCenterPayment (eulerCombination requiredDenominator)
open NonrealEulerApproximateCenterPayment (center_lower_with_slack approximate_inverse_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (C L M : PTm n) := succ (requiredDenominator (C*L) (M*two))

/-- Use the first positive integer above the error budget for the
finite product. Every factor and the tolerance are the original inputs. -/
theorem center_lower (p shifted square center inverse C L M : PTm n)
    (hC : Γ ⊢[PRAAx] le one C)
    (hCenter : Γ ⊢[PRAAx] canonical center) (hShift : Γ ⊢[PRAAx] canonical shifted)
    (hPrincipal : Γ ⊢[PRAAx] bounded p (two*(C*denominator C L M)) one)
    (hSquare : Γ ⊢[PRAAx] bounded square M one)
    (hNear : Γ ⊢[PRAAx] distanceBounded shifted center L (denominator C L M))
    (hInverse : Γ ⊢[PRAAx] bounded inverse (num 3) two)
    (hUnit : Γ ⊢[PRAAx] distanceBounded (qmul (eulerCombination p shifted square) inverse) qone one (num 4)) :
    Γ ⊢[PRAAx] lower center L (denominator C L M) :=
  center_lower_with_slack p shifted square center (denominator C L M) C L M two
    (Common.one_le_succ _) hC Common.one_le_two hCenter hShift hPrincipal hSquare hNear
    (approximate_inverse_lower _ _ hInverse hUnit) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerDirectShift
