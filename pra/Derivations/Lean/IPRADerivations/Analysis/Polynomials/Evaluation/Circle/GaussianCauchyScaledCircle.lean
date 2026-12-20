import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyCoefficientBound
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyCircle

/-! The exact finite Cauchy coefficient estimate works at an arbitrary
positive rational disk radius using only the original evaluation code. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_power)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalHorner (canonical qmul qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power powerF bound_congr bounded_product)
open GaussianRationalRoundedPower (qone_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderCauchyCoefficientBound (circleCap coefficient_bound_from_circle)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_lookup dilation_evaluation subst_dilated)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_orbit_cap (C d t A B a T : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] evaluatedCircle C t A B) :
    Γ ⊢[PRAAx] circleCap (dilated C d t) a T A B := by
  dsimp only [circleCap]
  ipra_enter [index] with [hC,h] using
    [subst_length,subst_dilated,subst_evaluatedCircle,subst_sampleCount,subst_samples]
  let a' := Syn.shift a
  let t' := Syn.shift T
  let z := entry (samples a' t') (var 0)
  have hz := (orbit_entry_unit (rotation a' t') (sampleCount a') (var 0) index (rotation_unit a' t')).andE₂
  exact bound_congr (dilation_evaluation (Syn.shift C) (Syn.shift d) (Syn.shift t) z hC).eqSymm
    (.eqRefl _) (.eqRefl _) (evaluated_at _ _ _ _ z h hz)

/-- Uniform unit-denominator circle bounds give the same cap on
every stored coefficient of the radius-normalized polynomial. -/
theorem normalized_coefficient_bounds (C d t A : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] evaluatedCircle C t A one) :
    Γ ⊢[PRAAx] GaussianEuclideanResidualRadius.coefficientBounds (dilated C d t) A := by
  unfold GaussianEuclideanResidualRadius.coefficientBounds GaussianMonicResidualRadius.euclideanCoefficientBounds
  ipra_enter [hi] with [hC,h] using [subst_length,subst_dilated,subst_evaluatedCircle]
  let i : PTm (n+1) := var 0
  let U := Syn.shift C
  let D := Syn.shift d
  let T := Syn.shift t
  let M := Syn.shift A
  let F := dilated U D T
  let e := monus D i
  let Δ := lt i (length F) :: Γ.map Fm.shift
  have atMost : Δ ⊢[PRAAx] le i D :=
    Order.le_of_lt_succ (lt_congr (.eqRefl _) (dilated_length U D T) hi)
  have read : Δ ⊢[PRAAx] coefficient F D e ≐ entry F i :=
    entry_congr (.eqRefl F) (Common.monus_of_eq ((eq_add_of_le atMost).eqTrans (add_comm _ _)))
  have hc : Δ ⊢[PRAAx] canonical (coefficient F D e) :=
    GaussianRationalHorner.canonical_congr (read.eqTrans (dilated_lookup U D T i atMost))
      (qmul_canonical _ _)
  have he : Δ ⊢[PRAAx] lt e (succ D) := Order.lt_succ_of_le (Common.monus_le_self D i)
  have cap := coefficient_bound_from_circle F D e M one (le_refl one) (dilated_length U D T) he hc
    (scaled_orbit_cap U D T M one _ _ hC h)
  exact bound_congr read (.eqRefl _) (.eqRefl _) cap

/-- A bound A/B on the original polynomial evaluated on radius u/v
gives the exact Cauchy estimate A·v^j/(B·u^j) on its j-th coefficient. -/
theorem coefficient_bound (C d j u v A B : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (hc : Γ ⊢[PRAAx] canonical (coefficient C d j))
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint u v) A B) :
    Γ ⊢[PRAAx] bounded (coefficient C d j) (pw v j*A) (pw u j*B) := by
  let t := radiusPoint u v
  let w := radiusPoint v u
  let c := coefficient C d j
  let F := dilated C d t
  let f := coefficient F d j
  have reverse : Γ ⊢[PRAAx] monus d (monus d j) ≐ j :=
    Common.monus_of_eq ((eq_add_of_le (Order.le_of_lt_succ hj)).eqTrans (add_comm _ _))
  have code : Γ ⊢[PRAAx] f ≐ qmul c (power t j) :=
    (dilated_lookup C d t (monus d j) (Common.monus_le_self d j)).eqTrans
      (qmul_congr (.eqRefl c) (congrAp2 powerF reverse (.eqRefl t)))
  have can : Γ ⊢[PRAAx] canonical f :=
    GaussianRationalHorner.canonical_congr code (qmul_canonical c (power t j))
  have cap : Γ ⊢[PRAAx] bounded f A B :=
    coefficient_bound_from_circle F d j A B hB (dilated_length C d t) hj can
      (scaled_orbit_cap C d t A B _ _ hC h)
  have hinv : Γ ⊢[PRAAx] qmul (power w j) (power t j) ≐ GaussianRationalReciprocal.qone :=
    (power_product w t j).eqSymm.eqTrans
      ((congrAp2 powerF (.eqRefl _) (GaussianRationalTravelScaling.inverse_radius u v hu hv)).eqTrans (qone_power j))
  have read : Γ ⊢[PRAAx] qmul (power w j) f ≐ c :=
    (qmul_congr (.eqRefl _) (code.eqTrans (qmul_commutative c (power t j)))).eqTrans
      (GaussianRationalInvertibleNorm.qmul_roundtrip _ _ _ hinv hc)
  have bp : Γ ⊢[PRAAx] bounded (power w j) (pw v j) (pw u j) :=
    bound_congr (radius_power v u j hu).eqSymm (.eqRefl _) (.eqRefl _)
      (radius_bounded (pw v j) (pw u j) (pw_one_le hu j))
  exact bound_congr read (.eqRefl _) (.eqRefl _)
    (bounded_product (power w j) f (pw v j) (pw u j) A B (pw_one_le hu j) hB bp cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle
