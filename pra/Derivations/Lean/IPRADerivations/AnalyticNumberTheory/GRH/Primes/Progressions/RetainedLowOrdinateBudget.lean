import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedLocalAxisBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLowOrdinateMargin

/-! The fixed low-ordinate center has a modulus-only denominator of
degree ten. Its original stored-chart width involves just one further
Taylor variation, of degree five in the report magnitude. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateBudget

open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalReportCostBound (Fits product sum raise digit dyadic base power)
open RetainedEulerCenterReadback (lipschitz squareCap stepDenFor)
open RetainedOffAxisReportCollar (doubledChart)
open RetainedLowOrdinateMargin (rate nonrealDen realDen denominator radiusDenominator)
open PrincipalCanonicalCostBound (commonBase compact_bound)
open RetainedAxisReportPrecision (size report_caps anchor_bounds)
open RetainedLocalAxisBudget (fixed_chart_caps precision_of_bound)
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportJT reportLT)
open QuarticTaylorCoefficientProgram (anchor)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem compact_fixed (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Fits Γ (succ q) (PrincipalNonzeroOrdinateUpper.compactCap q (doubledChart zero) (two*num 8)) 154 4 := by
  let V := succ q
  let k := digit (Γ := Γ) V
  have hJ : Γ ⊢[PRAAx] le (doubledChart zero) (two*(zero+num 12)) :=
    le_of_eq_add (d := num 16) (by unfold doubledChart; ipra_ring)
  have hH : Γ ⊢[PRAAx] le (two*num 8) (two*(zero+num 12)) := le_of_eq_add (d := num 8) (by ipra_ring)
  have comp := compact_bound q zero _ _ hq hJ hH
  have a : Fits Γ V (zero+num 8+num 8) 4 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx]
    num 16 ≐ zero+num 8+num 8) (.eqRefl _) (k 16 4 (by decide))
  have a₂ := le_congr (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _)) (.eqRefl _) (power 2 a)
  have two' : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (k 2 1 (by decide))
  have mag : Fits Γ V (commonBase q zero) 22 1 :=
    product (k 32 5 (by decide)) (product two' (product (product (k 256 8 (by decide)) (base (le_refl V))) a₂))
  exact le_trans comp (product (dyadic V 66) (power 4 mag))

theorem local_tenth_degree (q : PTm n) (hq : Γ ⊢[PRAAx] le one q) : Fits Γ (succ q) (denominator q) 814 10 := by
  let V := succ q
  let L := lipschitz q zero
  let M := squareCap q (doubledChart zero)
  let C := PrincipalNonzeroOrdinateUpper.compactCap q (doubledChart zero) (two*num 8)
  let R := rate q
  let k := digit (Γ := Γ) V
  have hV := Common.one_le_succ (Γ := Γ) q
  have caps := fixed_chart_caps (Γ := Γ) q
  have one' : Fits Γ V one 0 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 1 ≐ one) (.eqRefl _) (k 1 0 (by decide))
  have two' : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (k 2 1 (by decide))
  have eight := product (k 8 3 (by decide)) (base (le_succ_self q))
  have r : Fits Γ V R 129 2 := product eight caps.1
  have nrM : Fits Γ V M 82 1 :=
    le_trans (RetainedDoubledChartBudget.square_cap_doubled q zero) (product (k 128 7 (by decide)) caps.2)
  have nx := product (product (k 128 7 (by decide)) (power 4 (product (k 6 3 (by decide)) caps.1))) (product nrM two')
  have nEq : Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two)+one ≐ nonrealDen q := by
    change Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two)+one ≐
      succ (NonrealEulerCenterPayment.requiredDenominator (num 6*L) (M*two))
    ipra_ring
  have nr := le_congr nEq (.eqRefl _) (sum hV nx one')
  have cx := compact_fixed q hq
  have cr := product two' (product (sum hV two' cx) r)
  have rx := product (product (k 128 7 (by decide)) (power 4 (product (k 12 4 (by decide)) caps.1))) (product cr two')
  let P := two*((two+C)*R)
  have rEq : Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 12*L) (P*two)+one ≐ realDen q := by
    change Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 12*L) (P*two)+one ≐
      succ (NonrealEulerCenterPayment.requiredDenominator (num 12*L) (P*two))
    ipra_ring
  have re := le_congr rEq (.eqRefl _) (sum hV rx one')
  exact maximum_le (raise hV (by decide) (by decide) eight)
    (maximum_le re (raise hV (by decide) (by decide) nr))

theorem spatial_bound (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 4*radiusDenominator q J)
      ((unit (num 854)*pw (succ q) (num 10))*pw (size q J) (num 5)) := by
  let Q := pw (succ q) (num 10)
  let U := pw (size q J) (num 5)
  have k : Γ ⊢[PRAAx] num 8*(unit (num 814)*unit (num 37)) ≐ unit (num 854) :=
    (congrMul (pw_numeral 2 3).eqSymm (pw_add two _ _).eqSymm).eqTrans
      ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  have fit := mul_le_mul_left (num 8) (Common.mul_le_mul (local_tenth_degree q hq) (report_caps q J hq).andE₁)
  have reorder : Γ ⊢[PRAAx] num 8*((unit (num 814)*Q)*(unit (num 37)*U)) ≐
      (num 8*(unit (num 814)*unit (num 37)))*Q*U := by ipra_ring
  exact le_congr (by dsimp only [radiusDenominator]; ipra_ring) (reorder.eqTrans (congrMul (congrMul k (.eqRefl _)) (.eqRefl _))) fit

theorem precision_pays (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] RetainedReportRadiusBudget.precisionPays q J (reportLT N) (two*radiusDenominator q J) := by
  intro J
  let U := size q J
  let E := radiusDenominator q J
  let X := num 8*(two*E)
  have a := anchor_bounds q J hq
  have hU := le_trans (QuarticTaylorBudgets.anchor_positive J) a.andE₁
  have qA := le_congr (Common.mul_one_right (succ q)) (.eqRefl _)
    (mul_le_mul_left (succ q) (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J))
  have coeff : Fits Γ U (succ q) 1 1 :=
    le_congr (.eqRefl _) (congrMul (pw_one two).eqSymm (pw_one U).eqSymm) (le_trans qA a.andE₂)
  have x := le_trans (spatial_bound q J hq)
    (product (product (dyadic U 854) (power 10 coeff)) (power 5 (base (le_refl U))))
  have xf : Fits Γ U X 866 15 := le_congr
    (by dsimp only [X,E]; ipra_ring : Γ ⊢[PRAAx] num 4*(num 4*radiusDenominator q J) ≐ X) (.eqRefl _)
    (product (digit U 4 2 (by decide)) x)
  exact precision_of_bound q y N X (raise hU (by decide) (by decide) xf)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLowOrdinateBudget
