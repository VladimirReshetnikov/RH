import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenteredName

/-! Read the pole and the subtracted one on the same real ray and under
the same normalization as the original centered Euler name. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerPoleCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_numerator_norm radius_represents)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNamedDifference (difference_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (ofGaussian_canonical qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative swap_last)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderCenteredName (cube)
open PrimeRemainderCenteredTransform (distance_at_positive_node rateAt transform)
open PrimeRemainderEulerMeanRows (poleAndConstant)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleCharge (q b g : PTm n) : PTm n :=
  quotient (radiusPoint b g) (naturalPoint (phi q))

private theorem real_shift_floor (b g : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lower (qadd qone (radiusPoint g b)) one one := by
  let u := qadd qone (radiusPoint g b)
  have repr : Γ ⊢[PRAAx] u ≐ radiusPoint (b+g) b :=
    (qadd_congr (diagonal_point b hb).eqSymm (.eqRefl _)).eqTrans (radius_add_same b g b hb)
  have h : Γ ⊢[PRAAx] le (b*b) ((b+g)*(b+g)) :=
    Common.mul_le_mul (le_add_right b g) (le_add_right b g)
  exact lower_congr repr.eqSymm (.eqRefl _) (.eqRefl _)
    (lower_from_representation _ _ _ _ _ hb (le_refl _) (radius_represents (b+g) b hb)
      (le_congr (by ipra_ring : Γ ⊢[PRAAx] b*b ≐ one*one*(b*b))
        (((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul _)).eqTrans
          (radius_numerator_norm (b+g))).eqSymm h))

/-- Dividing the combined pole-and-one charge by 1+t leaves the
original reciprocal rate, with the totient normalization unchanged. -/
theorem shifted_pole_and_constant (q b g : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] quotient (poleAndConstant q b g) (qadd qone (radiusPoint g b)) ≐ poleCharge q b g := by
  let p := radiusPoint b g
  let t := radiusPoint g b
  let u := qadd qone t
  let v := reciprocal (naturalPoint (phi q))
  have hu : Γ ⊢[PRAAx] qmul u (reciprocal u) ≐ qone :=
    reciprocal_identity_of_lower _ one one (le_refl _) (le_refl _) (real_shift_floor b g hb)
  have expand : Γ ⊢[PRAAx] qmul p u ≐ qadd p qone :=
    (qmul_add p qone t).eqTrans (qadd_congr (qmul_one_right p (ofGaussian_canonical _ _ hg))
      (inverse_radius g b hg hb))
  have cancel : Γ ⊢[PRAAx] qmul (qmul p u) (reciprocal u) ≐ p :=
    (qmul_associative p u (reciprocal u)).eqTrans
      ((qmul_congr (.eqRefl p) hu).eqTrans (qmul_one_right p (ofGaussian_canonical _ _ hg)))
  exact (qmul_congr (qmul_congr expand.eqSymm (.eqRefl v)) (.eqRefl _)).eqTrans
    ((swap_last (qmul p u) v (reciprocal u)).eqTrans (qmul_congr cancel (.eqRefl v)))

/-- The original finite window expression has its pole charge and
point-one center subtracted after division by 1+t. -/
def chargedMoment (q a g E C : PTm n) : PTm n :=
  let t := rateAt a g
  quotient (qsub (qsub (quotient E (qadd qone t)) (poleCharge q (cube a) g)) C) t

theorem charged_moment_at_node (q a g E C : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] transform (qsub E (poleAndConstant q (cube a) g)) C (rateAt a g) ≐
      chargedMoment q a g E C := by
  let t := rateAt a g
  let u := qadd qone t
  let P := poleAndConstant q (cube a) g
  have read : Γ ⊢[PRAAx] quotient (qsub E P) u ≐ qsub (quotient E u) (poleCharge q (cube a) g) :=
    (right_product_difference E P (reciprocal u)).eqTrans
      (qsub_congr (.eqRefl _) (shifted_pole_and_constant q (cube a) g (pw_one_le ha (num 3)) hg))
  exact qmul_congr (qsub_congr read (.eqRefl C)) (.eqRefl _)

/-- A bound on the normalized strict-right Euler prefix and a bound on
the point-one center transfer directly to the exact charged transform. -/
theorem charged_moment_distance (q a g E E' C C' A B D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hD : Γ ⊢[PRAAx] le one D)
    (hE : Γ ⊢[PRAAx] distanceBounded E E' A D)
    (hC : Γ ⊢[PRAAx] distanceBounded C C' B D) :
    Γ ⊢[PRAAx] distanceBounded (chargedMoment q a g E C)
      (transform (qsub E' (poleAndConstant q (cube a) g)) C' (rateAt a g)) (cube a*(A+B)) D := by
  let P := poleAndConstant q (cube a) g
  have e := difference_distance E E' P P A zero D hD hE (distance_refl_zero P D hD)
  exact distance_congr (charged_moment_at_node q a g E C ha hg) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_at_positive_node ha hg hD (distance_congr (.eqRefl _) (.eqRefl _) (add_zero A) (.eqRefl _) e) hC)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderEulerPoleCharge
