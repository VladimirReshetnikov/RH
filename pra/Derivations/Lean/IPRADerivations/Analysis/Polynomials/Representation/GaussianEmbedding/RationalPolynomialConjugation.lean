import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerAccuracy
import IPRADerivations.Analysis.Polynomials.Representation.GaussianEmbedding.RationalPolynomialGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Core.InductTactics

/-! Conjugation commutes with Horner evaluation of rational coefficients.
A bound on the conjugation discrepancy of two inputs consequently
gives a bound on the corresponding output discrepancy. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Analysis.RationalPolynomialConjugation

open_ipra
open GaussianRationalConjugation (point point_congr point_add point_mul point_zero point_embed
  point_distance point_involution_canonical subst_point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den
  norm_from_distance_same)
open GaussianRationalHorner (evaluate horner hornerF horner_succ horner_zero canonical subst_horner)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup subst_coefficients)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalVariableHornerBudget (accuracy accuracy_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_value (P m z : PTm n) : Γ ⊢[PRAAx]
    point (evaluate (coefficients P m) z) ≐ evaluate (coefficients P m) (point z) := by
  have h (t : PTm n) (ht : Γ ⊢[PRAAx] le t m) : Γ ⊢[PRAAx]
      point (horner (coefficients P m) z t) ≐ horner (coefficients P m) (point z) t := by
    ipra_induct_upto t
    · exact (point_congr (horner_zero _ _)).eqTrans (point_zero.eqTrans (horner_zero _ _).eqSymm)
    · ipra_step [ih,hj] with [ht] using [subst_coefficients,subst_point,subst_horner]
      have e := coefficient_lookup (Syn.shift P) _ _ (le_trans hj ht)
      exact (point_congr (horner_succ _ _ _)).eqTrans ((point_add _ _).eqTrans
        ((qadd_congr ((point_mul _ _).eqTrans (qmul_congr ih (.eqRefl _)))
          ((point_congr e).eqTrans ((point_embed _).eqTrans e.eqSymm))).eqTrans (horner_succ _ _ _).eqSymm))
  have len := coefficients_length (Γ := Γ) P m
  exact (point_congr (congrAp3 hornerF len (.eqRefl _) (.eqRefl _))).eqTrans
    ((h m (le_refl _)).eqTrans (congrAp3 hornerF len.eqSymm (.eqRefl _) (.eqRefl _)))

theorem reverse_conjugate {x y A B : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hy : Γ ⊢[PRAAx] canonical y)
    (h : Γ ⊢[PRAAx] distanceBounded (point y) x A B) :
    Γ ⊢[PRAAx] distanceBounded (point x) y A B :=
  distance_congr (.eqRefl _) (point_involution_canonical _ hy) (.eqRefl _) (.eqRefl _)
    (point_distance _ _ _ _ hB (distance_symmetric _ _ _ _ hB h))

theorem compare_conjugate (P m H R x z : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hz : Γ ⊢[PRAAx] bounded z H one)
    (near : Γ ⊢[PRAAx] distanceBounded (point x) z one
      (accuracy (coefficients P m) (one+H) (R+R))) :
    Γ ⊢[PRAAx] distanceBounded (point (evaluate (coefficients P m) x))
      (evaluate (coefficients P m) z) one (R+R) := by
  have h := le_trans hR (le_add_right R R)
  have d := accuracy_positive (coefficients P m) (one+H) _ h
  have b := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) d near) hz
  exact distance_congr (point_value _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianRationalVariableHornerBudget.evaluation _ _ _ _ _ h b
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (le_add_left _ one) hz) near)

#print axioms point_value
#print axioms reverse_conjugate
#print axioms compare_conjugate

end LeanProofs.IPRA.Analysis.RationalPolynomialConjugation
