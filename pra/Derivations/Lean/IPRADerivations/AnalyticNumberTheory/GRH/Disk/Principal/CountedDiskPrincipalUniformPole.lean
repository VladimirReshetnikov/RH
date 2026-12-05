import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPoleCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedAxisGridDistance

/-! A pole neighborhood independent of the counted length and the
stored degree, with a direct integer membership test on the report mesh. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformPole

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_pair positive_product evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalTranslation (evaluate_congr)
open CountedDiskPrincipalPoleCollar (polePoint stored_pole_lower)
open PrincipalRightUniformDerivative (innerNumerator valueCap scheduled_distance)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedLocalEvaluatorAgreement (centeredQuery subst_centeredQuery)
open RetainedWideVertexAgreement (query_eq_vertex)
open RationalNormalForm (normalize_well_formed)
open CountedDiskPrincipalSplitChart (reportSplitStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (q J : PTm n) := (num 8*q)*succ (valueCap q J)

private theorem pole_vertex (J : PTm n) : Γ ⊢[PRAAx] polePoint J ≐ centeredVertex J one zero one zero := by
  have z : Γ ⊢[PRAAx] polePoint J ≐ centeredQuery J one one zero (one*zero) one := by
    change Γ ⊢[PRAAx] centeredQuery J one one zero zero one ≐ centeredQuery J one one zero (one*zero) one
    ipra_congr (centeredQuery (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,(by ipra_ring),.eqRefl _] using [subst_centeredQuery]
  exact z.eqTrans (query_eq_vertex J one zero one zero (le_refl one))

/-- All original stored degrees preserve a 1/(4q) principal floor in
this fixed neighborhood once the original report length reaches eight. -/
theorem stored_lower (q J L w : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 8)) (cw : Γ ⊢[PRAAx] canonical w)
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one (denominator q J)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) w) two (num 8*q) := by
  let z := centeredVertex J one zero one zero
  let k := succ (reportSplitStage q J L)
  let A := valueCap q J
  let B := num 8*q
  let D := denominator q J
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hB (Common.one_le_succ A)
  have hz := centered_vertex_three_eighths_gap (Γ := Γ) J one zero one zero (le_refl one)
    (by ipra_le 1) (by ipra_le 3) (zero_le _) (zero_le _)
  have cz : Γ ⊢[PRAAx] canonical z := canonical_pair _ _ (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))
  have diff := scheduled_distance q J k w z D hq hw hz cw cz hD (distance_symmetric _ _ _ _ hD near)
  have pay : Γ ⊢[PRAAx] le (A*B) (one*D) := le_congr (.eqRefl _) (by dsimp only [D,denominator,A,B]; ipra_ring)
    (mul_le_mul_right B (le_succ_self A))
  have ref : Γ ⊢[PRAAx] lower (evaluate (source q J k) z) (two+one) B := lower_congr (evaluate_congr (.eqRefl _) (pole_vertex J)) (by ipra_ring)
    (.eqRefl _) (stored_pole_lower q J L hq hL)
  exact lower_after_error _ _ two one B (le_refl one) hB ref (distance_radius_mono _ _ _ _ one B hD hB pay diff)

/-- The literal integer squared-distance guard pays the uniform pole
collar on the original counted mesh. -/
theorem at_vertex (q J L S H i j : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (near : Γ ⊢[PRAAx] RetainedAxisGridDistance.withinAxis S H i j (denominator q J)) :
    Γ ⊢[PRAAx] lower (evaluate (source q J (succ (reportSplitStage q J L))) (centeredVertex J S H i j)) two (num 8*q) :=
  stored_lower q J L _ hq hL (centered_vertex_three_eighths_gap J S H i j hS hl hr hj hH)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS))
    (RetainedAxisGridDistance.distance_to_axis J S H i j _ hS
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hq) (Common.one_le_succ _)) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalUniformPole
