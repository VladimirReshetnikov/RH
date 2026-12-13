import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUniformSlope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUnitRate

/-! One radius works at every common refinement of the real
half-period. The reciprocal is computed once at denominator two.
The resulting quotient converges to one on shrinking signed steps. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUniformUnit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameReciprocal (name_fast product_one_left)
open GaussianNameRingLaws (oneF)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open TerminalVacuumJacobiLocalStepBudget (neighborhood)
open TerminalVacuumJacobiSigmaChartZero (derivativeF derivativeData inverseF inverseData)
open TerminalVacuumJacobiSigmaDerivativeNameApart (height derivative_apart)
open TerminalVacuumJacobiSigmaUniformSlope (slope sampleBits slope_at)
open TerminalVacuumJacobiSigmaUnitRate (precision normalized)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev qF : PR 2 := TerminalVacuumJacobiQuotientName.nameF
def nameF : PR 2 := multiplyF inverseF qF
def data (m d H : PTm n) (u v : ZT n) :=
  multiplyData inverseF qF (inverseData d H) (slope m d H u v)
def working (d H t : PTm n) := precision inverseF derivativeF (inverseData d H) (derivativeData d H) t
def radius (d H t : PTm n) := neighborhood d one (working d H t)
def clock (m d H t : PTm n) (u v : ZT n) := sampleBits m d (working d H t) u v

theorem derivative_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN derivativeF (derivativeData d H) :=
  TerminalVacuumJacobiDerivativeName.point_name two d H one (ZT.ofNat one) (ZT.ofNat zero)
    Common.one_le_two hd (le_congr (zabs_ofNat zero).eqSymm (.eqRefl _) (zero_le _))

theorem inverse_name (d H : PTm n) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN inverseF (inverseData d H) :=
  name_fast derivativeF (height d H) (derivativeData d H) (derivative_name d H hd) (derivative_apart d H hd)

theorem unit_rate (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size u v))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t)*size u v) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 nameF j (data m d H u v)) qone one (unit t) := by
  have hg := derivative_name d H hd
  have h := product_one_left derivativeF (height d H) (derivativeData d H) hg (derivative_apart d H hd)
  have hw : Γ ⊢[PRAAx] le (working d H t) j := le_trans (le_add_left _ _) late
  exact normalized inverseF derivativeF qF (inverseData d H) (derivativeData d H)
    (slope m d H u v) t j (inverse_name d H hd) hg h hw
    (slope_at m d H _ _ u v hm hd hH step small (le_trans late (le_add_right _ _)))

#print axioms derivative_name
#print axioms inverse_name
#print axioms unit_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUniformUnit
