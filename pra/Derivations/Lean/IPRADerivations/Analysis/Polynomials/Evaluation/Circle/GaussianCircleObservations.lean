import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCircleCutoff
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianDyadicApproximation

/-! # Rotation data from an outer circle bound

Use the same low coefficients for the center and for every point
on the orbit. Truncation adds at most 1/Q to the sample error and
leaves the center unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalOrbitRows (orbit_entry_unit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle
  (evaluatedCircle subst_evaluatedCircle)
open GaussianBalancedRadiusSyntax (unit subst_unit)
open GaussianCircleTruncation (shorten subst_shorten shorten_length shorten_center
  shorten_error cutoffDegree subst_cutoffDegree)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalConjugation (point point_congr point_distance subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono_same)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalHorner (evaluate subst_evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalPowerAlgebra (unit_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C k l d D x w A Q p B i : PTm n} {f : PTm 2}

theorem circle_row_bound (l : PTm n) (hi : Γ ⊢[PRAAx] lt i (unit (succ k))) :
    Γ ⊢[PRAAx] bounded (entry (circleRows k l) i) one one :=
  unit_bounded _ (orbit_entry_unit (rotation k l) _ i hi (rotation_unit k l)).andE₂

theorem shorten_observations (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] le (cutoffDegree p B Q) d)
    (cap : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (succ p) p) B one)
    (h : Γ ⊢[PRAAx] circleApprox f C D k l x w A Q) :
    Γ ⊢[PRAAx] circleApprox f (shorten C d) d k l x w (succ A) Q := by
  refine .andI (shorten_length C d) (.andI ?_ ?_)
  · exact distance_congr (.eqRefl _) (point_congr (shorten_center C d).eqSymm)
      (.eqRefl _) (.eqRefl _) (distance_radius_mono_same hq (le_succ_self A) h.andE₂.andE₁)
  ipra_enter [hi] with [hp,hq,hd,cap] using [subst_cutoffDegree,subst_evaluatedCircle,
    subst_radiusPoint,PTm.subst_succ,subst_shorten,subst_distanceBounded,subst_point,
    subst_evaluate,subst_entry,subst_circleRows,subst_inst2,subst_unit]
  have err := shorten_error hp hq hd cap (circle_row_bound (Syn.shift l) hi)
  have near := point_distance _ _ _ _ hq (distance_symmetric _ _ _ _ hq err)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by simp only [Syn.shift]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hq near (h.andE₂.andE₂.allOpen.wk.impE hi))

#print axioms circle_row_bound
#print axioms shorten_observations

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
