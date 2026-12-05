import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedChart
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBound

/-! The original principal and retained charts centered at the physical
pole with explicit, stage-independent coefficient caps. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalChartNormalization

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open GaussianRationalHorner (evaluate qzero canonical canonical_pair qadd qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPolynomialDilation (dilated)
open GaussianRationalTravelScaling (radius)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanResidualRadius (coefficientBounds subst_coefficientBounds)
open GeneratedExponentTables (count)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderNormalizedChart (physicalChart physical_chart_length physical_chart_coefficients
  physical_chart_evaluation physical_chart_center)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorActiveWeight (quarterScale)
open PrincipalTaylorSplit (source source_length)
open PrincipalTaylorUniformCoefficientBound (quarterTable sourceCoefficientCap source_coefficients_bounded)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (termCountFor)
open RationalNormalForm (normalize_well_formed)
open RetainedTaylorHornerRefinement (tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem canonical_pole (J : PTm n) : Γ ⊢[PRAAx] canonical (polePoint J) := by
  have vertex : Γ ⊢[PRAAx] canonical (centeredVertex J one zero one zero) :=
    canonical_pair _ _ (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))
  exact GaussianRationalHorner.canonical_congr (pole_point_eq_vertex J) vertex

private theorem bounds_of_equal_buffer (C C' M : PTm n) (h : Γ ⊢[PRAAx] C ≐ C')
    (bounds : Γ ⊢[PRAAx] coefficientBounds C' M) : Γ ⊢[PRAAx] coefficientBounds C M := by
  have e := Prf.eqSubst (Ax := PRAAx) (Γ := Γ) (coefficientBounds (var 0) (var 1) : Fm PTm 2)
    ![C',M] ![C,M] (fun i => by fin_cases i; exact h.eqSymm; exact .eqRefl M) (by simpa using bounds)
  simpa only [subst_coefficientBounds,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using e

def principalChart (q J k : PTm n) : PTm n :=
  physicalChart (source q J k) (pred (termCountFor q J k)) (polePoint J)
    (PrincipalRightUniformDerivative.innerNumerator J) (num 8)

def principalCap (q J : PTm n) : PTm n :=
  sourceCoefficientCap q J*PrincipalRightUniformDerivative.outerNumerator J

theorem principal_length (q J k : PTm n) :
    Γ ⊢[PRAAx] length (principalChart q J k) ≐ succ (pred (termCountFor q J k)) :=
  physical_chart_length _ _ _ _ _

/-- Uniform at every actual principal Taylor stage and every order of the
physical, pole-centered chart at scale 1/8. -/
theorem principal_coefficients (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientBounds (principalChart q J k) (principalCap q J) := by
  let C := source q J k
  let d := pred (termCountFor q J k)
  let p := PrincipalRightUniformDerivative.innerNumerator J
  let A := PrincipalRightUniformDerivative.outerNumerator J
  have point : Γ ⊢[PRAAx] bounded (polePoint J) p (num 8) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (centered_vertex_three_eighths_gap J one zero one zero (le_refl _)
        (le_congr (.eqRefl _) (Common.mul_one_right two).eqSymm Common.one_le_two)
        (le_of_eq_add (d := num 3) (by ipra_ring)) (zero_le _) (zero_le _))
  have buffer : Γ ⊢[PRAAx] dilated C d (radius A (num 8)) ≐ quarterTable q J k := by
    change Γ ⊢[PRAAx] dilated C d (radius A (num 8)) ≐ dilated C d (quarterScale J)
    ipra_congr (dilated (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl C,.eqRefl d,PrincipalRightUniformDerivative.outer_radius_is_quarter J]
  exact physical_chart_coefficients C d (polePoint J) (sourceCoefficientCap q J) p (num 8)
    (Common.one_le_succ (num 7)) point
    (bounds_of_equal_buffer _ _ _ buffer (source_coefficients_bounded q J k hq))

theorem principal_evaluation (q J k u : PTm n) :
    Γ ⊢[PRAAx] evaluate (principalChart q J k) u ≐
      evaluate (source q J k) (qadd (polePoint J) (qmul (radiusPoint one (num 8)) u)) :=
  physical_chart_evaluation _ _ _ _ _ _ (source_length q J k) (Common.one_le_succ (num 7)) (canonical_pole J)

theorem principal_floor (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let k := succ (CountedDiskPrincipalSplitChart.reportSplitStage q J L)
    Γ ⊢[PRAAx] lower (evaluate (principalChart q J k) qzero) (num 3) (num 8*q) :=
  lower_congr (physical_chart_center _ _ _ _ _ (source_length _ _ _)
    (Common.one_le_succ (num 7)) (canonical_pole J)).eqSymm (.eqRefl _) (.eqRefl _)
    (stored_pole_lower q J L hq hL)

def retainedChart (q b J k s : PTm n) : PTm n :=
  physicalChart (tableAt q b J k s) (pred (termCountFor q J k)) (polePoint J)
    (RetainedTaylorDegreeBudget.innerNumerator J) (num 128)

def retainedCap (q J : PTm n) : PTm n :=
  RetainedTaylorDegreeBudget.magnitude q J*RetainedTaylorDegreeBudget.outerNumerator J

theorem retained_length (q b J k s : PTm n) :
    Γ ⊢[PRAAx] length (retainedChart q b J k s) ≐ succ (pred (termCountFor q J k)) :=
  physical_chart_length _ _ _ _ _

/-- The actual original retained buffer has a uniform coefficient cap
after exact pole centering at physical scale 1/128. -/
theorem retained_coefficients (q b J k s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor
      (RetainedCharacterDyadicCycle.cyclePrecision q zero)) s) :
    Γ ⊢[PRAAx] coefficientBounds (retainedChart q b J k s) (retainedCap q J) := by
  let C := tableAt q b J k s
  let d := pred (termCountFor q J k)
  let p := RetainedTaylorDegreeBudget.innerNumerator J
  have left : Γ ⊢[PRAAx] le one (num 32*one) := le_of_eq_add (d := num 31) (by ipra_ring)
  have right : Γ ⊢[PRAAx] le one (num 4*one) := le_of_eq_add (d := num 3) (by ipra_ring)
  have near : Γ ⊢[PRAAx] bounded (polePoint J) p (num 128) :=
    bound_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedReportVertexAgreement.equivalent_inner_radius J _
        (RightGridVertexTranslation.centered_vertex_inner_disk J one zero one zero (le_refl _) left right
          (zero_le _) (zero_le _)))
  exact physical_chart_coefficients C d (polePoint J) (RetainedTaylorDegreeBudget.magnitude q J) p (num 128)
    (Common.one_le_succ (num 127)) near
    (RetainedTaylorOuterBound.bounded_table q b J k s hq hb hs (RetainedTaylorOuterBudget.corrected_outer_cap_le_magnitude q J))

theorem retained_evaluation (q b J k s u : PTm n) :
    Γ ⊢[PRAAx] evaluate (retainedChart q b J k s) u ≐
      evaluate (tableAt q b J k s) (qadd (polePoint J) (qmul (radiusPoint one (num 128)) u)) :=
  physical_chart_evaluation _ _ _ _ _ _
    ((RetainedTaylorDegreeRefinement.table_length q b J k s).eqTrans
      (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k)))
    (Common.one_le_succ (num 127)) (canonical_pole J)


/-- One certificate packages the uniform coefficient cap and the exact
original principal sample at physical offset 1/a³. -/
theorem principal_cubic_chart (q J k a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] coefficientBounds (principalChart q J k) (principalCap q J) ⋏
      (evaluate (principalChart q J k) (radiusPoint (num 8) (pw a (num 3))) ≐
        evaluate (source q J k) (qadd (polePoint J) (radiusPoint one (pw a (num 3))))) :=
  .andI (principal_coefficients q J k hq)
    (PrimeRemainderNormalizedChart.physical_chart_cubic_mesh _ _ _ _ _ _ (source_length q J k)
      (Common.one_le_succ (num 7)) ha (canonical_pole J))

/-- The retained table has its own coefficient cap and exactly the same
physical sampling offset, with its original phase precision guard. -/
theorem retained_cubic_chart (q b J k s a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor
      (RetainedCharacterDyadicCycle.cyclePrecision q zero)) s) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] coefficientBounds (retainedChart q b J k s) (retainedCap q J) ⋏
      (evaluate (retainedChart q b J k s) (radiusPoint (num 128) (pw a (num 3))) ≐
        evaluate (tableAt q b J k s) (qadd (polePoint J) (radiusPoint one (pw a (num 3))))) :=
  .andI (retained_coefficients q b J k s hq hb hs)
    (PrimeRemainderNormalizedChart.physical_chart_cubic_mesh _ _ _ _ _ _
      ((RetainedTaylorDegreeRefinement.table_length q b J k s).eqTrans
        (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k)))
      (Common.one_le_succ (num 127)) ha (canonical_pole J))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderOriginalChartNormalization
