import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalEulerOperand
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness

/-!
# The Euler operand against the pole minus the logarithmic derivative

This module is about Gaussian rationals only. Let `x` be a displacement from a pole with
`1/g ≤ |x| ≤ 1`, let `W`, `M` be two numbers (a Dirichlet prefix and its logarithmic prefix), and
let `Gv`, `Gd` be a value and a derivative with

    |Gv - x·W| ≤ Av/U,   |Gd - (W - x·M)| ≤ Ad/U,   |Gv| ≥ 1/B,   |Gd| ≤ Cap.

* `pole_split`: `(W - x·M) / (x·W) = 1/x - M/W`, for invertible `x`, `W` and `x·W`.
* `euler_against_pole_model`: if `2·B·Av ≤ U` and `|E·W - M| ≤ Ae/De`, then

      |E - (1/x - Gd/Gv)| ≤ (2·B·Ad + 2·B²·Cap·Av) / U + 2·B·Ae / De.

`PrimeRemainderPrincipalPoleAlgebra.logarithmic_pole_split` and
`PrimeRemainderPrincipalEulerOperand.report_against_euler_operand` are the case of a real
displacement `x = g/b`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedInverseApartness (factor_lower)
open GaussianInverseBinomialRows (negative_congr negative_product)
open GaussianNamedDifference (difference_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (canonical positive_product qadd qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalLowerBounds (lower lower_congr reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient quotient_distance)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderPrincipalEulerOperand (cancel_finite_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The pole split.** For invertible `x`, `W` and `x·W`,
`(W - x·M) / (x·W) = 1/x - M/W`. -/
theorem pole_split (x W M F G Z : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hG : Γ ⊢[PRAAx] le one G) (hZ : Γ ⊢[PRAAx] le one Z)
    (hW : Γ ⊢[PRAAx] lower W one F) (hx : Γ ⊢[PRAAx] lower x one G)
    (hxW : Γ ⊢[PRAAx] lower (qmul x W) one Z) :
    Γ ⊢[PRAAx] quotient (qadd W (qmul x (qnegative M))) (qmul x W) ≐
      qsub (reciprocal x) (quotient M W) := by
  let v := reciprocal x
  let w := reciprocal W
  let z := qmul x W
  let P := qmul v w
  let m := qnegative M
  have vw : Γ ⊢[PRAAx] qmul W w ≐ qone := reciprocal_identity_of_lower W one F (le_refl _) hF hW
  have xv : Γ ⊢[PRAAx] qmul x v ≐ qone := reciprocal_identity_of_lower x one G (le_refl _) hG hx
  have wz : Γ ⊢[PRAAx] qmul (reciprocal z) z ≐ qone :=
    (qmul_commutative (reciprocal z) z).eqTrans
      (reciprocal_identity_of_lower z one Z (le_refl _) hZ hxW)
  have inv : Γ ⊢[PRAAx] qmul z P ≐ qone :=
    (qmul_shuffle x W v w).eqTrans ((qmul_congr xv vw).eqTrans
      (qmul_one_right _ GaussianRationalSyntheticDivision.qone_canonical))
  have zInv : Γ ⊢[PRAAx] reciprocal z ≐ P :=
    ((qmul_one_right (reciprocal z) (reciprocal_canonical z)).eqSymm.eqTrans
      (qmul_congr (.eqRefl _) inv.eqSymm)).eqTrans
      (qmul_roundtrip _ _ _ wz (qmul_canonical _ _))
  have first : Γ ⊢[PRAAx] qmul P W ≐ v :=
    (qmul_commutative P W).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative v w)).eqTrans
      (qmul_roundtrip W w v vw (reciprocal_canonical x)))
  have second : Γ ⊢[PRAAx] qmul P (qmul x m) ≐ qnegative (quotient M W) := by
    refine ((qmul_commutative P (qmul x m)).eqTrans ((qmul_shuffle x m v w).eqTrans
      (qmul_congr xv (.eqRefl _)))).eqTrans ?_
    exact ((qmul_commutative qone (qmul m w)).eqTrans
      (qmul_one_right _ (qmul_canonical _ _))).eqTrans (negative_product M w).eqSymm
  exact ((qmul_congr (.eqRefl _) zInv).eqTrans
    ((qmul_commutative (qadd W (qmul x m)) P).eqTrans (qmul_add P W (qmul x m)))).eqTrans
    (qadd_congr first second)

/-- `v - (v - E) = E` for canonical `v` and `E`. -/
theorem sub_sub_cancel (v E : PTm n) (hv : Γ ⊢[PRAAx] canonical v)
    (hE : Γ ⊢[PRAAx] canonical E) : Γ ⊢[PRAAx] qsub v (qsub v E) ≐ E := by
  let d := qsub v E
  have sum : Γ ⊢[PRAAx] v ≐ qadd d E :=
    (add_sub_right E v hv).eqSymm.eqTrans (qadd_commutative E d)
  exact (qsub_congr sum (.eqRefl d)).eqTrans (qadd_sub_cancel d E hE)

/-- **The Euler operand against the pole model.** From the comparisons of a value with `x·W` and
of a derivative with `W - x·M`, a lower bound for the value, an upper bound for the derivative,
and the comparison of `E·W` with `M`, the operand `E` is close to `1/x - Gd/Gv`. -/
theorem euler_against_pole_model (Gv Gd x W M E B Cap g Av Ad U Ae De : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hg : Γ ⊢[PRAAx] le one g) (hU : Γ ⊢[PRAAx] le one U)
    (hDe : Γ ⊢[PRAAx] le one De)
    (hGv : Γ ⊢[PRAAx] lower Gv one B) (hGd : Γ ⊢[PRAAx] bounded Gd Cap one)
    (hx : Γ ⊢[PRAAx] lower x one g) (hx1 : Γ ⊢[PRAAx] bounded x one one)
    (hE : Γ ⊢[PRAAx] canonical E)
    (val : Γ ⊢[PRAAx] distanceBounded Gv (qmul x W) Av U)
    (der : Γ ⊢[PRAAx] distanceBounded Gd (qsub W (qmul x M)) Ad U)
    (payV : Γ ⊢[PRAAx] le (Av*(two*B)) U)
    (euler : Γ ⊢[PRAAx] distanceBounded (qmul E W) M Ae De) :
    Γ ⊢[PRAAx] distanceBounded E (qsub (reciprocal x) (quotient Gd Gv))
      ((Ad*(two*B)+Cap*((two*B)*B*Av))*De+((two*B)*Ae)*U) (U*De) := by
  let F := two*B
  let v := reciprocal x
  let Y := qmul x W
  let Z := qsub W (qmul x M)
  let Q := quotient M W
  let L := quotient Gd Gv
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ Common.one_le_two hB
  have model : Γ ⊢[PRAAx] lower Y one F :=
    lower_after_relative_error Gv Y one B one hB (le_refl one) hGv
      (distance_radius_mono Gv Y Av U (one*one) F hU hF
        (le_congr (.eqRefl _) (by ipra_ring) payV) val)
  have wFloor : Γ ⊢[PRAAx] lower W one F :=
    lower_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right F)
      (factor_lower W x one F one hF (le_refl one)
        (lower_congr (qmul_commutative x W) (.eqRefl _) (.eqRefl _) model) hx1)
  have numerator : Γ ⊢[PRAAx] Z ≐ qadd W (qmul x (qnegative M)) :=
    qadd_congr (.eqRefl W) ((negative_congr (qmul_commutative x M)).eqTrans
      ((negative_product M x).eqTrans (qmul_commutative (qnegative M) x)))
  have modelRead : Γ ⊢[PRAAx] quotient Z Y ≐ qsub v Q :=
    (qmul_congr numerator (.eqRefl _)).eqTrans (pole_split x W M F g F hF hg hF wFloor hx model)
  have close := quotient_distance Z Gd Y Gv Ad Av F B Cap U hF hB hU model hGv hGd
    (distance_symmetric _ _ _ _ hU der) (distance_symmetric _ _ _ _ hU val)
  have chart : Γ ⊢[PRAAx] distanceBounded L (qsub v Q) (Ad*F+Cap*(F*B*Av)) U :=
    distance_symmetric _ _ _ _ hU
      (distance_congr modelRead (.eqRefl _) (.eqRefl _) (.eqRefl _) close)
  have compare := cancel_finite_factor M W E Ae De F hDe hF hE wFloor euler
  have shift : Γ ⊢[PRAAx] distanceBounded (qsub v Q) (qsub v E) (zero+F*Ae) De :=
    difference_distance v v Q E zero (F*Ae) De hDe (distance_refl_zero v De hDe) compare
  have both := distance_triangle _ _ _ _ _ _ _ hU hDe chart shift
  have flipped : Γ ⊢[PRAAx] distanceBounded (qsub v L) (qsub v (qsub v E))
      (zero+((Ad*F+Cap*(F*B*Av))*De+(zero+F*Ae)*U)) (U*De) :=
    difference_distance v v L (qsub v E) zero _ (U*De) (positive_product _ _ hU hDe)
      (distance_refl_zero v (U*De) (positive_product _ _ hU hDe)) both
  exact distance_symmetric _ _ _ _ (positive_product _ _ hU hDe)
    (distance_congr (.eqRefl _) (sub_sub_cancel v E (reciprocal_canonical x) hE)
      (show Γ ⊢[PRAAx] zero+((Ad*(two*B)+Cap*((two*B)*B*Av))*De+(zero+(two*B)*Ae)*U) ≐
        (Ad*(two*B)+Cap*((two*B)*B*Av))*De+((two*B)*Ae)*U by ipra_ring) (.eqRefl _) flipped)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerPrincipalQuotient
