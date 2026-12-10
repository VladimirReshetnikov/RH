import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalQuotient

/-!
# The Euler operand against the pole model, for a displacement of any size

This module is about Gaussian rationals only. `PrimeWindowTowerPrincipalQuotient.euler_against_pole_model`
is stated for a displacement `x` from the pole with `1/g ≤ |x| ≤ 1`. The upper bound is used once,
to pass from the lower bound `|x·W| ≥ 1/(2B)` to a lower bound of `W`. With `|x| ≤ X` the same
proof gives `|W| ≥ 1/(2B·X)`:

* `euler_against_pole_model_cap`: let `1/g ≤ |x| ≤ X`, and let `Gv`, `Gd`, `W`, `M`, `E` satisfy

      `|Gv − x·W| ≤ Av/U`,  `|Gd − (W − x·M)| ≤ Ad/U`,  `|Gv| ≥ 1/B`,  `|Gd| ≤ Cap`,
      `2·B·Av ≤ U`,  `|E·W − M| ≤ Ae/De`;

  then `|E − (1/x − Gd/Gv)| ≤ (2·B·Ad + 2·B²·Cap·Av)/U + 2·B·X·Ae/De`.

Not proved here: all the comparisons are hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (factor_lower)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical positive_product qadd qmul)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderPrincipalEulerOperand (cancel_finite_factor)
open PrimeWindowTowerPrincipalQuotient (pole_split sub_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The Euler operand against the pole model, with `|x| ≤ X`.** -/
theorem euler_against_pole_model_cap (Gv Gd x W M E B Cap g X Av Ad U Ae De : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hg : Γ ⊢[PRAAx] le one g) (hX : Γ ⊢[PRAAx] le one X)
    (hU : Γ ⊢[PRAAx] le one U) (hDe : Γ ⊢[PRAAx] le one De)
    (hGv : Γ ⊢[PRAAx] lower Gv one B) (hGd : Γ ⊢[PRAAx] bounded Gd Cap one)
    (hx : Γ ⊢[PRAAx] lower x one g) (hxX : Γ ⊢[PRAAx] bounded x X one)
    (hE : Γ ⊢[PRAAx] canonical E)
    (val : Γ ⊢[PRAAx] distanceBounded Gv (qmul x W) Av U)
    (der : Γ ⊢[PRAAx] distanceBounded Gd (qsub W (qmul x M)) Ad U)
    (payV : Γ ⊢[PRAAx] le (Av*(two*B)) U)
    (euler : Γ ⊢[PRAAx] distanceBounded (qmul E W) M Ae De) :
    Γ ⊢[PRAAx] distanceBounded E (qsub (reciprocal x) (quotient Gd Gv))
      ((Ad*(two*B)+Cap*((two*B)*B*Av))*De+(((two*B)*X)*Ae)*U) (U*De) := by
  have hF : Γ ⊢[PRAAx] le one (two*B) := positive_product _ _ Common.one_le_two hB
  have hG : Γ ⊢[PRAAx] le one ((two*B)*X) := positive_product _ _ hF hX
  have hUD : Γ ⊢[PRAAx] le one (U*De) := positive_product _ _ hU hDe
  have model : Γ ⊢[PRAAx] lower (qmul x W) one (two*B) :=
    lower_after_relative_error Gv (qmul x W) one B one hB (le_refl one) hGv
      (distance_radius_mono Gv (qmul x W) Av U (one*one) (two*B) hU hF
        (le_congr (.eqRefl _) (by ipra_ring) payV) val)
  have wFloor : Γ ⊢[PRAAx] lower W one ((two*B)*X) :=
    factor_lower W x one (two*B) X hF hX
      (lower_congr (qmul_commutative x W) (.eqRefl _) (.eqRefl _) model) hxX
  have modelRead : Γ ⊢[PRAAx] quotient (qsub W (qmul x M)) (qmul x W) ≐
      qsub (reciprocal x) (quotient M W) :=
    (qmul_congr (qadd_congr (.eqRefl W) ((negative_congr (qmul_commutative x M)).eqTrans
      ((negative_product M x).eqTrans (qmul_commutative (qnegative M) x)))) (.eqRefl _)).eqTrans
      (pole_split x W M ((two*B)*X) g (two*B) hG hg hF wFloor hx model)
  have chart : Γ ⊢[PRAAx] distanceBounded (quotient Gd Gv) (qsub (reciprocal x) (quotient M W))
      (Ad*(two*B)+Cap*((two*B)*B*Av)) U :=
    distance_symmetric _ _ _ _ hU
      (distance_congr modelRead (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (quotient_distance (qsub W (qmul x M)) Gd (qmul x W) Gv Ad Av (two*B) B Cap U hF hB hU
          model hGv hGd (distance_symmetric _ _ _ _ hU der) (distance_symmetric _ _ _ _ hU val)))
  have both : Γ ⊢[PRAAx] distanceBounded (quotient Gd Gv) (qsub (reciprocal x) E)
      ((Ad*(two*B)+Cap*((two*B)*B*Av))*De+(zero+((two*B)*X)*Ae)*U) (U*De) :=
    distance_triangle _ _ _ _ _ _ _ hU hDe chart
      (difference_distance (reciprocal x) (reciprocal x) (quotient M W) E zero (((two*B)*X)*Ae) De
        hDe (distance_refl_zero (reciprocal x) De hDe)
        (cancel_finite_factor M W E Ae De ((two*B)*X) hDe hG hE wFloor euler))
  exact distance_symmetric _ _ _ _ hUD
    (distance_congr (.eqRefl _) (sub_sub_cancel (reciprocal x) E (reciprocal_canonical x) hE)
      (by ipra_ring) (.eqRefl _)
      (difference_distance (reciprocal x) (reciprocal x) (quotient Gd Gv) (qsub (reciprocal x) E)
        zero ((Ad*(two*B)+Cap*((two*B)*B*Av))*De+(zero+((two*B)*X)*Ae)*U) (U*De) hUD
        (distance_refl_zero (reciprocal x) (U*De) hUD) both))

#print axioms euler_against_pole_model_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FarRightPrincipalQuotient
