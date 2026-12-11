import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactorLog
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! First-order control of the original squared-norm logarithm around
the unit. The quadratic error is summable for reciprocal prime rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormLogLinear

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical qadd positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone qone_bounded bound_congr)
open GaussianRationalSyntheticDivision (qone_canonical qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_triangle_same)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open CountedDiskMercatorFactorLog (center_sample_error)
open CountedDiskMercatorLogStep (paid_norm_log_step normNum normDen)
open CountedDiskMercatorLogCell (realTwice correction_error logError)
open CountedDiskMercatorRadialStep (relativeStep)
open CountedDiskMercatorRadialTelescope (logSample)
open GaussianPositiveRationalLogarithmSignedIncrement (budget observed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem one_le_four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := by ipra_le!

private theorem lower_at_unit_neighbour (z : PTm n)
    (h : Γ ⊢[PRAAx] distanceBounded z qone (num 3) (num 4)) :
    Γ ⊢[PRAAx] lower z one (num 4) :=
  lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit z (num 3) (num 4) one_le_four (by ipra_le!) h)

private theorem unit_relative_step (h : PTm n) (hc : Γ ⊢[PRAAx] canonical h)
    (hOne : Γ ⊢[PRAAx] lower (qone : PTm n) one (num 4)) :
    Γ ⊢[PRAAx] relativeStep qone h ≐ h := by
  have inverse := reciprocal_identity_of_lower (qone : PTm n) one (num 4) (le_refl _) one_le_four hOne
  unfold relativeStep
  ipra_gauss_eq with [inverse, hc]

/-- A reciprocal bound on the increment gives a reciprocal-square
remainder. The logarithm is the original norm observation. -/
theorem linear_at_unit (p h C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] canonical h) (small : Γ ⊢[PRAAx] bounded h (num 3) (num 4))
    (step : Γ ⊢[PRAAx] bounded h C D) :
    Γ ⊢[PRAAx] distanceBounded (logSample p (qadd qone h)) (realTwice h)
      (num 8208*C*C*unit p+num 31*(D*D)) ((D*D)*unit p) := by
  let y := qadd qone h
  let U := unit p
  let J := U*U
  let DD := D*D
  let Q := logSample p y
  let One := logSample p qone
  let O := observed p p (normNum qone) (normDen qone) (normNum y) (normDen y)
  have hU := unit_positive (Γ := Γ) p
  have hD2 : Γ ⊢[PRAAx] le one DD := by ipra_pos with [hD] using [DD]
  have nearY : Γ ⊢[PRAAx] distanceBounded y qone (num 3) (num 4) :=
    bound_congr (qadd_sub_cancel qone h hc).eqSymm (.eqRefl _) (.eqRefl _) small
  have lowY := lower_at_unit_neighbour y nearY
  have lowOne := lower_at_unit_neighbour (Γ := Γ) (qone : PTm n) (MetricTactics.distance_refl one_le_four)
  have capY : Γ ⊢[PRAAx] bounded y two one := by
    ipra_radius_mono (GaussianReconstructionRoots.norm_from_distance y qone (num 3) (num 4) one one
      one_le_four (le_refl one) nearY qone_bounded)
  have logStep := paid_norm_log_step p p qone h C D (num 4) qone_canonical hc hD one_le_four
    (GaussianCoefficientNameBounds.bounded_radius_mono_one Common.one_le_two qone_bounded) capY lowOne lowY step
  have linear := correction_error qone h (num 4) C D one_le_four hD lowOne step
  have read : Γ ⊢[PRAAx] realTwice (relativeStep qone h) ≐ realTwice h := by
    ipra_congr (realTwice (var 0) : PTm 1) with [unit_relative_step h hc lowOne]
  have hJ := positive_product _ _ hU hU
  have against : Γ ⊢[PRAAx] distanceBounded O (realTwice h) (logError (num 4) C D p) (DD*J) :=
    distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hD2 hJ) logStep
      (distance_radius_scale hD2 hJ (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) linear))
  have canon := GaussianPositiveRationalLogarithm.sample_canonical (Γ := Γ) p (normNum qone) (normDen qone)
  have canonQ := GaussianPositiveRationalLogarithm.sample_canonical (Γ := Γ) p (normNum y) (normDen y)
  have delta : Γ ⊢[PRAAx] qsub Q (qsub Q One) ≐ One := by
    dsimp only [Q, One, logSample]
    ipra_gauss_eq with [canon, canonQ]
  have shift : Γ ⊢[PRAAx] distanceBounded Q O (num 25) U :=
    bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _) (MetricTactics.bounded_of_distance_zero hU (center_sample_error p))
  ipra_metric_chain [shift, against] with [hD2, hU] using [DD, J, U, logError, budget]

/-- The same bound on a canonical value, measured directly by
its distance to one. -/
theorem linear_of_near_unit (p z C D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] canonical z) (small : Γ ⊢[PRAAx] distanceBounded z qone (num 3) (num 4))
    (step : Γ ⊢[PRAAx] distanceBounded z qone C D) :
    Γ ⊢[PRAAx] distanceBounded (logSample p z) (realTwice (qsub z qone))
      (num 8208*C*C*unit p+num 31*(D*D)) ((D*D)*unit p) := by
  ipra_transport (linear_at_unit p (qsub z qone) C D hD (GaussianRationalMetric.qsub_canonical _ _) small step)
    with [GaussianRationalLinearProduct.add_sub_right qone z hc]

#print axioms linear_of_near_unit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskNormLogLinear
