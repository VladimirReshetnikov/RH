import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOriginalUniformCollar

/-! A degree-thirty polynomial bounds the shared width denominator of
the original retained contour. The direct three-factor payment uses a
degree-twenty-three bound on its nonprincipal-square branch. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDirectCollarWidth

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open RetainedAxisReportPrecision (size)
open PrincipalCanonicalCostBound (commonBase retained_bounds retainedRate)
open PrincipalReportCostBound (Fits raise product sum digit power)
open RetainedEulerCenterReadback (lipschitz squareCap stepDenFor)
open RetainedOffAxisReportCollar (doubledChart)
open OneSidedReportScaleTerms (reportJT reportLT)
open RetainedReportVertexMinimum (minimumAt)
open CountedGridResolutionTerm (resolutionT)
open PrincipalPoleOrdinateFloor (height)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le)
open RetainedOriginalUniformCollar (widthDenominatorFor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonreal_degree (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Fits Γ (size q J) (stepDenFor true q J (doubledChart J)) 199 23 := by
  let U := size q J
  let L := lipschitz q J
  let M := squareCap q (doubledChart J)
  have pos := le_trans (QuarticTaylorBudgets.anchor_positive J) (RetainedAxisReportPrecision.anchor_bounds q J hq).andE₁
  have k := digit (Γ := Γ) U
  have charts := RetainedAxisReportPrecision.report_caps q J hq
  have lip : Fits Γ U L 37 5 := charts.andE₁
  have sq : Fits Γ U (squareCap q J) 23 3 := charts.andE₂
  have m := le_trans (RetainedDoubledChartBudget.square_cap_doubled q J) (product (k 128 7 (by decide)) sq)
  have t : Fits Γ U two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (k 2 1 (by decide))
  have raw := product (product (k 128 7 (by decide)) (power 4 (product (k 6 3 (by decide)) lip))) (product m t)
  have E : Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two)+num 1 ≐
      stepDenFor true q J (doubledChart J) := by
    change Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two)+num 1 ≐
      succ (NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two))
    ipra_ring
  exact le_congr E (.eqRefl _) (sum pos raw (k 1 0 (by decide)))

/-- The entire vertical interval has one inverse-polynomial width.
Both its degree and dyadic coefficient are independent of the inputs. -/
theorem width_bound (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Fits Γ (size q J) (widthDenominatorFor true q J) 452 30 := by
  let U := size q J
  let V := commonBase q J
  have hU := le_trans (QuarticTaylorBudgets.anchor_positive J) (RetainedAxisReportPrecision.anchor_bounds q J hq).andE₁
  have bigger : Γ ⊢[PRAAx] le U V := by dsimp only [V,commonBase,U]; ipra_le 31*sl (zero_le (size q J))
  have hV := le_trans hU bigger
  have c := retained_bounds q J hq
  have t : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (digit V 2 1 (by decide))
  have ax : Fits Γ V (two*retainedRate q J) 302 30 := raise hV (by decide) (by decide) (product t c.1)
  have k := product (digit V 4 2 (by decide)) c.2
  have n0 := nonreal_degree q J hq
  have n1 := le_trans n0 (mul_le_mul_left (unit (num 199)) (pw_le_pw (num 23) bigger))
  have n2 := raise hV (d := 302) (b := 30) (by decide) (by decide) (product (digit V 4 2 (by decide)) n1)
  have all : Fits Γ V (widthDenominatorFor true q J) 302 30 := maximum_le ax (maximum_le k n2)
  have base : Γ ⊢[PRAAx] V ≐ unit (num 5)*U :=
    congrMul (pw_numeral (Γ := Γ) 2 5).eqSymm (.eqRefl _)
  have fac : Γ ⊢[PRAAx] pw (unit (num 5)) (num 30) ≐ unit (num 150) :=
    (pw_pow two _ _).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have coeff : Γ ⊢[PRAAx] unit (num 302)*unit (num 150) ≐ unit (num 452) :=
    (pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have e := (congrAp2 powF (.eqRefl (num 30)) base).eqTrans
    ((pw_mul_bases _ U _).eqTrans (congrMul fac (.eqRefl _)))
  exact le_congr (.eqRefl _) ((congrMul (.eqRefl _) e).eqTrans
    ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul coeff (.eqRefl _)))) all

/-- Every original ordinate passes whenever the horizontal displacement
is at most the reciprocal of the explicit degree-thirty polynomial. -/
theorem polynomial_minimum (q y N S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    let J := reportJT q y
    let H := J+num 8
    (Γ ⊢[PRAAx] le j (two*(S*H))) →
    (Γ ⊢[PRAAx] le ((unit (num 452)*pw (size q J) (num 30))*height i S) S) →
    (Γ ⊢[PRAAx] minimumAt q J (resolutionT q (reportLT N) H) S H i j) := by
  intro J H hj near
  exact RetainedOriginalUniformCollar.minimum_with true q y N S i j hq hS hj
    (le_trans (mul_le_mul_right (height i S) (width_bound q J hq)) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDirectCollarWidth
