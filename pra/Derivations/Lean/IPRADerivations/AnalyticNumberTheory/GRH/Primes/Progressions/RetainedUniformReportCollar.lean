import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedReportCollarGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedAxisReportCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedOffAxisReportCollar

/-! A uniform horizontal collar of real part one works at every
original ordinate. Its width and sufficient report length depend only
on the modulus and analytic chart, independently of the mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUniformReportCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open PrincipalPoleOrdinateFloor (height)
open RetainedAxisCenter (centerDenominator)
open RetainedOffAxisReportCollar (shift)
open RetainedReportVertexMinimum (minimumAt)
open CountedGridResolutionTerm (resolutionT)
open GaussianRootSchedule (binaryLength)
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At smaller doubled heights the rectangular displacement fits inside
the axis disk. At larger heights this fixed inverse height is admissible. -/
def rate (q J : PTm n) := num 4*centerDenominator q J

def widthDenominator (q J : PTm n) :=
  let R := rate q J
  maximum (two*R) (num 4*shift q J R)

def precisionPays (q J L : PTm n) : Fm PTm n :=
  RetainedAxisReportCollar.precisionPays q J L ⋏ RetainedOffAxisReportCollar.precisionPays q J L (rate q J)

/-- A sufficient lower bound on 128 times the literal report length. -/
def lengthThreshold (q J : PTm n) :=
  maximum (unit (binaryLength (num 8*RetainedAxisReportCollar.axisDenominator q J)+num 539))
    (unit (binaryLength (num 8*(two*shift q J (rate q J)))+num 539))

theorem precision_of_length (q J L : PTm n)
    (h : Γ ⊢[PRAAx] le (lengthThreshold q J) (num 128*L)) :
    Γ ⊢[PRAAx] precisionPays q J L :=
  .andI (RetainedAxisReportCollar.precision_pays_of_length q J L (le_trans (maximum_left _ _) h))
    (RetainedReportRadiusBudget.precision_pays_of_length _ _ _ _ (le_trans (maximum_right _ _) h))

theorem chart_of_quarter_width (S i : PTm n) (h : Γ ⊢[PRAAx] le (num 4*height i S) S) :
    Γ ⊢[PRAAx] le S (num 32*i) ⋏ le i (num 4*S) := by
  let d := height i S
  have a : Γ ⊢[PRAAx] le S (i+d) :=
    le_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_comm _ _)) (le_add_ad S i)
  have b : Γ ⊢[PRAAx] le i (S+d) := le_add_ad i S
  refine .andI ?_ ?_
  · ipra_le 4*sl a + sl h + 28*sl (zero_le i) + 2*sl (zero_le S)
  · ipra_le sl b + sl h + 2*sl (zero_le S) + 3*sl (zero_le d)

/-- Every original vertical index is accepted throughout the same
horizontal collar of the line with real part one. -/
theorem minimum (q J L S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (horizontal : Γ ⊢[PRAAx] le (widthDenominator q J*height i S) S)
    (budget : Γ ⊢[PRAAx] precisionPays q J L) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j := by
  let H := J+num 8
  let A := centerDenominator q J
  let R := rate q J
  let E := shift q J R
  let x := height i S
  let y := height (two*j) (S*(two*H))
  have hA : Γ ⊢[PRAAx] le one A := pw_one_le (Common.one_le_succ _) _
  have four : Γ ⊢[PRAAx] le (num 4) R :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 4) hA)
  have hR : Γ ⊢[PRAAx] le one R := le_trans (Common.one_le_succ (num 3)) four
  have hx : Γ ⊢[PRAAx] le (two*R*x) S := le_trans (mul_le_mul_right x (maximum_left _ _)) horizontal
  have he : Γ ⊢[PRAAx] le (num 4*E*x) S := le_trans (mul_le_mul_right x (maximum_right _ _)) horizontal
  have admission := chart_of_quarter_width S i (le_trans (mul_le_mul_right x (le_trans four
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right R Common.one_le_two)))) hx)
  refine (lt_or_le (R*y) S).orE ?_ ?_
  · exact RetainedAxisReportCollar.minimum_of_axis q J L S i j hq.wk hS.wk admission.andE₁.wk admission.andE₂.wk
      hj.wk (RetainedReportCollarGeometry.within_axis_of_strip S H i j R hx.wk (le_of_lt Prf.hyp0)) budget.andE₁.wk
  · exact RetainedOffAxisReportCollar.minimum q J L S i j R hq.wk hS.wk hj.wk hR.wk Prf.hyp0 he.wk budget.andE₂.wk

/-- Once the report length is large enough, all original ordinates
in the collar pass, with no vertex-specific height or precision premise. -/
theorem minimum_of_length (q J L S i j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*(J+num 8))))
    (horizontal : Γ ⊢[PRAAx] le (widthDenominator q J*height i S) S)
    (length : Γ ⊢[PRAAx] le (lengthThreshold q J) (num 128*L)) :
    Γ ⊢[PRAAx] minimumAt q J (resolutionT q L (J+num 8)) S (J+num 8) i j :=
  minimum q J L S i j hq hS hj horizontal (precision_of_length q J L length)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUniformReportCollar
