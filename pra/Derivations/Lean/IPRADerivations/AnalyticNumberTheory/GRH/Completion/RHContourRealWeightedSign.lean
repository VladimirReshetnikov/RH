import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealObservedCentre

/-! The real-axis margin step can use the scaled model. The
nonnegative multiplier is allowed to vanish at the anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedSign

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinitePolePilotTransfer (coefficientRows)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bounded_product_one_left qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_one positiveTerms positive_multiply positive_sum)
open JoinNoGoOrder (lower_one)
open PositivityBoundAbstract (positivity_upper upperNum upperDen)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open RationalValueBounds (upper)
open RHContourRealObservedCentre (distance_at_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Give the one-sided root-sum bound from the actual zeroth moment
after multiplication by a nonnegative weight. The explicit part
and the model-scaled error are bounded at the physical center. -/
theorem root_upper (W V : PTm 2)
    (N y d Q p G Ψ Hp Hm C Su St A F E2n E2d Bmn Bmd Bcn Bcd : PTm n)
    (len : Γ ⊢[PRAAx] length Q ≐ succ d)
    (can : Γ ⊢[PRAAx] canonicalCoefficients Q d (succ d))
    (obs : Γ ⊢[PRAAx] coefficientRows W V N d y Q p)
    (signs : Γ ⊢[PRAAx] positiveTerms W N y)
    (read : Γ ⊢[PRAAx] evaluate Q qzero ≐ qsub G (qsub Hp Hm))
    (headPos : Γ ⊢[PRAAx] positive Hp)
    (headNeg : Γ ⊢[PRAAx] bounded Hm Bmn Bmd)
    (model : Γ ⊢[PRAAx] distanceBounded G Ψ E2n E2d)
    (weightedModel : Γ ⊢[PRAAx] qmul A Ψ ≐ qadd (qsub St Su) C)
    (hA : Γ ⊢[PRAAx] positive A) (hF : Γ ⊢[PRAAx] bounded A F one)
    (regular : Γ ⊢[PRAAx] bounded C Bcn Bcd)
    (hBm : Γ ⊢[PRAAx] le one Bmd) (hE2 : Γ ⊢[PRAAx] le one E2d) (hBc : Γ ⊢[PRAAx] le one Bcd) :
    Γ ⊢[PRAAx] upper (fstT Su) (fstT St)
      (upperNum (F*one) (unit p) one one (F*Bmn) Bmd (F*E2n) E2d one Bcn Bcd)
      (upperDen (unit p) one Bmd E2d one Bcd) := by
  let posHead := qmul A Hp
  let negHead := qmul A Hm
  let germ := qmul A G
  let window := qmul A (sum W N y)
  have headPlus := positive_multiply A Hp hA headPos
  have headMinus := bounded_product_one_left hBm hF headNeg
  have windowSign := (positive_multiply A (sum W N y) hA (positive_sum W N y signs)).andE₂
  have wread : Γ ⊢[PRAAx] qmul A (evaluate Q qzero) ≐ qmul qone (qsub germ (qsub posHead negHead)) :=
    (qmul_congr (.eqRefl _) read).eqTrans (by ipra_gauss_eq using [germ,posHead,negHead])
  have agree : Γ ⊢[PRAAx] distanceBounded window (qmul qone (qsub germ (qsub posHead negHead)))
      (F*one) (unit p) :=
    distance_congr (.eqRefl _) wread (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one (unit_positive p) hF (distance_at_zero W V N y d Q p len can obs))
  have modelRead : Γ ⊢[PRAAx] qmul A Ψ ≐ qsub C (qmul qone (qsub Su St)) :=
    weightedModel.eqTrans (by ipra_gauss_eq)
  have error : Γ ⊢[PRAAx] distanceBounded germ (qsub C (qmul qone (qsub Su St))) (F*E2n) E2d :=
    distance_congr (.eqRefl _) modelRead (.eqRefl _) (.eqRefl _) (distance_mul_left_one hE2 hF model)
  exact positivity_upper window germ posHead negHead qone C qone Su St (F*one) (unit p)
    one one (F*Bmn) Bmd (F*E2n) E2d one one Bcn Bcd (unit_positive p) (le_refl _) (le_refl _) hBm hE2
    (le_refl _) (le_refl _) hBc windowSign agree positive_one lower_one headPlus.andE₂ headMinus
    error positive_one lower_one regular

#print axioms root_upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealWeightedSign
