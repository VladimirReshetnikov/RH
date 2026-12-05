import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLocalAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.PrincipalCanonicalCostBound

/-! The height-zero chart has fixed radius and coefficient anchor. Its
Euler payment grows only as the fifth power of the modulus. Moving the
axis bound to an original report chart costs one Taylor variation. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisBudget

open_ipra
open LeanProofs.IPRA.Analysis
open PrincipalReportCostBound (Fits product sum raise digit dyadic base power)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorDegreeBudget (outerNumerator magnitude radius_numerators)
open RetainedLocalAxisMargin (denominator radiusDenominator)
open RetainedEulerCenterReadback (lipschitz squareCap stepDenFor)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open OneSidedReportScaleTerms (reportJT reportLT)
open CountedGridResolutionTerm (precisionExponentT)
open RetainedAxisReportPrecision (report_caps anchor_bounds size size_lower)
open RetainedReportRadiusBudget (binary_length_le_of_unit binary_length_ge_of_unit precision_exponent_lower)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem square {V x : PTm n} {c e : ℕ} (h : Fits Γ V x c e) : Fits Γ V (pw x two) (c*2) (e*2) :=
  le_congr (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl x)) (.eqRefl _) (power 2 h)

theorem fixed_chart_caps (q : PTm n) : Fits Γ (succ q) (lipschitz q zero) 126 1 ∧
    Fits Γ (succ q) (squareCap q zero) 75 1 := by
  let V := succ q
  let R := outerNumerator (zero : PTm n)
  let M := magnitude q zero
  let L := lipschitz q zero
  let Z := squareCap q zero
  have hV := Common.one_le_succ (Γ := Γ) q
  have k := digit (Γ := Γ) V
  have one' : Fits Γ V one 0 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 1 ≐ one) (.eqRefl _) (k 1 0 (by decide))
  have two' : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (k 2 1 (by decide))
  have j : Fits Γ V (zero+num 12) 4 0 := le_congr (zero_add _).eqSymm (.eqRefl _) (k 12 4 (by decide))
  have a : Fits Γ V (anchor zero) 18 0 := product (dyadic V 10) (square j)
  have sa : Fits Γ V (succ (anchor zero)) 19 0 :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] anchor zero+one ≐ succ (anchor zero)) (.eqRefl _) (sum hV a one')
  have m : Fits Γ V M 49 1 := product (product (dyadic V 11) (base (le_refl V))) (square sa)
  have r : Fits Γ V R 25 0 := le_trans (radius_numerators zero).andE₂.andE₁ (product (dyadic V 7) a)
  have h := product (product m r) r
  have l : Fits Γ V L 126 1 := sum hV one' (sum hV (product h r) h)
  have z : Fits Γ V Z 75 1 := sum hV two' (product m r)
  exact ⟨l,z⟩

theorem local_fifth_degree (q : PTm n) : Fits Γ (succ q) (denominator q) 600 5 := by
  let V := succ q
  let L := lipschitz q zero
  let Z := squareCap q zero
  have hV := Common.one_le_succ (Γ := Γ) q
  have k := digit (Γ := Γ) V
  have one' : Fits Γ V one 0 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 1 ≐ one) (.eqRefl _) (k 1 0 (by decide))
  have two' : Fits Γ V two 1 0 := le_congr (by ipra_ring : Γ ⊢[PRAAx] num 2 ≐ two) (.eqRefl _) (k 2 1 (by decide))
  have fixed := fixed_chart_caps (Γ := Γ) q
  have l := fixed.1
  have z := fixed.2
  have raw := product (product (k 128 7 (by decide)) (power 4 (product (k 6 3 (by decide)) l))) (product z two')
  have e : Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (Z*two)+one ≐
      stepDenFor true q zero zero := by
    change Γ ⊢[PRAAx] NonrealEulerCenterPayment.requiredDenominator (num 6*L) (Z*two)+one ≐
      succ (NonrealEulerCenterPayment.requiredDenominator (num 6*L) (Z*two))
    ipra_ring
  have cap := le_congr e (.eqRefl _) (sum hV raw one')
  exact maximum_le (raise hV (by decide) (by decide) (product (k 4 2 (by decide)) (base (le_succ_self q)))) cap

/-- The radius denominator of the actual stored test is bounded by
2^640 (q+1)^5 U^5, with U the original report magnitude. -/
theorem spatial_bound (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 4*radiusDenominator q J)
      ((unit (num 640)*pw (succ q) (num 5))*pw (size q J) (num 5)) := by
  let B := denominator q
  let L := lipschitz q J
  let Q := pw (succ q) (num 5)
  let U := pw (size q J) (num 5)
  have k : Γ ⊢[PRAAx] num 8*(unit (num 600)*unit (num 37)) ≐ unit (num 640) :=
    (congrMul (pw_numeral 2 3).eqSymm (pw_add two _ _).eqSymm).eqTrans
      ((pw_add two _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _)))
  have fit := mul_le_mul_left (num 8) (Common.mul_le_mul (local_fifth_degree (Γ := Γ) q) (report_caps q J hq).andE₁)
  have reorder : Γ ⊢[PRAAx] num 8*((unit (num 600)*Q)*(unit (num 37)*U)) ≐
    (num 8*(unit (num 600)*unit (num 37)))*Q*U := by ipra_ring
  exact le_congr (by dsimp only [radiusDenominator]; ipra_ring) (reorder.eqTrans (congrMul (congrMul k (.eqRefl _)) (.eqRefl _))) fit

/-- A common scalar budget for fixed-height charts, measured in the
original report magnitude. -/
theorem precision_of_bound (q y N X : PTm n) (hx : Fits Γ (size q (reportJT q y)) X 900 20) :
    let J := reportJT q y
    Γ ⊢[PRAAx] le (binaryLength X+num 539) (precisionExponentT q (reportLT N) (J+num 8)) := by
  intro J
  let U := size q J
  let v := binaryLength U
  have e : Γ ⊢[PRAAx] unit (num 900)*pw (unit v) (num 20) ≐ unit (num 900+num 20*v) :=
    ((congrMul (.eqRefl _) (pw_pow two _ _)).eqTrans (pw_add two _ _).eqSymm).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have bits := binary_length_le_of_unit X _ (le_trans hx (le_congr (.eqRefl _) e
    (mul_le_mul_left (unit (num 900)) (pw_le_pw (num 20) (binary_length_correct U).andE₁))))
  have vfloor := binary_length_ge_of_unit _ _ (size_lower (Γ := Γ) q y)
  have total : Γ ⊢[PRAAx] le ((num 900+num 20*v)+num 539) (num 90*v) := by
    ipra_le 24*sl vfloor + 46*sl (zero_le v) + 25*sl (zero_le one)
  exact le_trans (add_le_add_right (num 539) bits) (le_trans total
    (precision_exponent_lower q J (reportLT N) (QuarticTaylorBudgets.strictBinaryLength_positive _)))

/-- The original counted precision pays the local-axis disk even when
its center was first estimated in a different chart. -/
theorem precision_pays (q y N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let J := reportJT q y
    Γ ⊢[PRAAx] RetainedReportRadiusBudget.precisionPays q J (reportLT N) (two*radiusDenominator q J) := by
  intro J
  let U := size q J
  let R := radiusDenominator q J
  let X := num 8*(two*R)
  have ineq := (anchor_bounds q J hq).andE₂
  have qA := le_congr (Common.mul_one_right (succ q)) (.eqRefl _) (mul_le_mul_left (succ q) (QuarticTaylorBudgets.anchor_positive (Γ := Γ) J))
  have coeff : Fits Γ U (succ q) 1 1 :=
    le_congr (.eqRefl _) (congrMul (pw_one two).eqSymm (pw_one U).eqSymm) (le_trans qA ineq)
  have x := le_trans (spatial_bound q J hq)
    (product (product (dyadic U 640) (power 5 coeff)) (power 5 (base (le_refl U))))
  have xf : Fits Γ U X 647 10 := le_congr
    (by dsimp only [X,R]; ipra_ring : Γ ⊢[PRAAx] num 4*(num 4*radiusDenominator q J) ≐ X) (.eqRefl _)
    (product (digit U 4 2 (by decide)) x)
  have hU := le_trans (QuarticTaylorBudgets.anchor_positive J) (anchor_bounds q J hq).andE₁
  exact precision_of_bound q y N X (raise hU (by decide) (by decide) xf)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLocalAxisBudget
