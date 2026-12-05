import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPoleCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedEulerCenterReadback
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalFirstOrderPolynomial

/-! Recenter the original stored L-function polynomials at physical s = 1.
The new coordinate is exactly s - 1, so the first coefficient has the
normalization needed for the regularized logarithmic response. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalFirstOrderPolynomial (slope)
open GaussianRationalHorner (evaluate qadd)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalTranslation (translated ascending_constant ascending_coefficient evaluate_congr translated_length
  translation_evaluation)
open GaussianRationalTranslationStages (stage_succ stage_zero remaining)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor strictBinaryLength_positive anchor_at_least_1024)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedTaylorEvaluationName (clock)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedWideVertexAgreement (query_eq_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pole_point_eq_vertex (J : PTm n) :
    Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J one zero one zero := by
  have h : Γ ⊢[PRAAx] polePoint J ≐ centeredQuery J one one zero (one*zero) one := by
    unfold polePoint
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl J,.eqRefl one,.eqRefl one,.eqRefl zero,(by ipra_ring),.eqRefl one] using [subst_centeredQuery]
  exact h.eqTrans (query_eq_vertex J one zero one zero (le_refl one))

def centeredTable (C d J : PTm n) : PTm n := translated C d (polePoint J)

theorem centered_length (C d J : PTm n) :
    Γ ⊢[PRAAx] length (centeredTable C d J) ≐ succ d :=
  translated_length C d (polePoint J)

theorem centered_value (C d J t : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (centeredTable C d J) t ≐ evaluate C (qadd (polePoint J) t) :=
  translation_evaluation C d (polePoint J) t hC

theorem constant_at_one (C d J : PTm n) :
    Γ ⊢[PRAAx] coefficient (centeredTable C d J) d zero ≐ evaluate C (polePoint J) :=
  ascending_constant C d (polePoint J)

/-- The true first row is the synthetic quotient at s = 1, without
a dilation factor from the contour's normalized circle. -/
theorem linear_at_one (C d J : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] coefficient (centeredTable C d J) d one ≐ slope C (polePoint J) d := by
  let z := polePoint J
  have hstep := stage_succ (Γ := Γ) C d z zero
  have he : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.quotient
      (GaussianRationalTranslationStages.stage C d z zero) z (remaining d zero) ≐
      GaussianRationalSyntheticDivision.quotient C z d := by
    unfold remaining
    ipra_congr (GaussianRationalSyntheticDivision.quotient (var 0) (var 1) (var 2) : PTm 3)
      with [stage_zero C d z,.eqRefl z,monus_zero d]
  exact (ascending_coefficient C d z one hd).eqTrans
    (evaluate_congr (hstep.eqTrans he) (.eqRefl z))

/-- The finite logarithmic derivative used for the constant part of
the prime remainder, expressed using the untranslated polynomial. -/
def logDerivativeAtOne (C d J : PTm n) : PTm n :=
  quotient (slope C (polePoint J) d) (evaluate C (polePoint J))

theorem log_derivative_coefficients (C d J : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] quotient (coefficient (centeredTable C d J) d one)
      (coefficient (centeredTable C d J) d zero) ≐ logDerivativeAtOne C d J := by
  unfold logDerivativeAtOne
  ipra_congr (quotient (var 0) (var 1) : PTm 2)
    with [linear_at_one C d J hd, constant_at_one C d J]

theorem scheduled_degree_positive (q J k : PTm n) :
    Γ ⊢[PRAAx] le one (pred (termCountFor q J k)) := by
  let A := QuarticTaylorCoefficientProgram.anchor J
  let V := pw two (num 7)*A
  let M := pw two (num 11)*succ q*pw (succ A) two
  have hA : Γ ⊢[PRAAx] le two A :=
    le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) (anchor_at_least_1024 J)
  have hp : Γ ⊢[PRAAx] le one (pw two (num 7)) :=
    GaussianFactorBudget.power_positive _ _ Common.one_le_two
  have hV : Γ ⊢[PRAAx] le two V :=
    le_trans hA (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hp))
  have hbits : Γ ⊢[PRAAx] le one (k+QuarticTaylorBudgets.strictBinaryLength (two*M*V)) :=
    le_trans (strictBinaryLength_positive _) (le_add_left _ _)
  have hcount : Γ ⊢[PRAAx] le two (termCountFor q J k) :=
    le_trans hV (le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V hbits))
  exact Order.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le
    (QuarticTaylorBudgets.termCountFor_positive q J k)) hcount)

/-- Use the same stage as the original retained Cauchy name at precision s. -/
def retainedTable (s q o J : PTm n) : PTm n :=
  tableAt q o J (clock s) (coefficientPrecisionFor q J (clock s))

theorem retained_length (s q o J : PTm n) :
    Γ ⊢[PRAAx] length (retainedTable s q o J) ≐ succ (pred (termCountFor q J (clock s))) :=
  (RetainedTaylorDegreeRefinement.table_length q o J (clock s) _).eqTrans
    (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J (clock s)))

theorem retained_center_readback (s q o J : PTm n) :
    Γ ⊢[PRAAx] coefficient (centeredTable (retainedTable s q o J) (pred (termCountFor q J (clock s))) J)
      (pred (termCountFor q J (clock s))) zero ≐ RetainedEulerCenterReadback.center s q o J one zero zero :=
  (constant_at_one _ _ _).eqTrans
    ((evaluate_congr (.eqRefl _) (pole_point_eq_vertex J)).eqTrans
      (RetainedTaylorEvaluationName.sample_at s q o J (centeredVertex J one zero one zero)).eqSymm)

/-- At the actual principal report stage the center coefficient has
the same explicit floor as the original polynomial. -/
theorem principal_center_lower (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let k := succ (CountedDiskPrincipalSplitChart.reportSplitStage q J L)
    let C := PrincipalTaylorSplit.source q J k
    let d := pred (termCountFor q J k)
    Γ ⊢[PRAAx] lower (coefficient (centeredTable C d J) d zero) (num 3) (num 8*q) :=
  lower_congr (constant_at_one _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (CountedDiskPrincipalPoleCollar.stored_pole_lower q J L hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderChartCenter
