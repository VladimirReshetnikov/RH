import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistChoiceCount
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Convert the finite mollifier product approximation into the primitive
L-value margin. The threshold charges one inverse Gamma factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMollifierMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower lower_congr cancel_bounded_product)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalLowerPerturbation (fractional_factor_lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (multiplication_difference)
open TwistChoiceCount (gammaExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If Gamma is bounded away from zero, cancel it in the product error
before applying the lower bound for the mollified value. -/
theorem mollifier_margin_ratio (g l m B A E F P : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F)
    (gamma : Γ ⊢[PRAAx] lower g one B) (mollifier : Γ ⊢[PRAAx] bounded m A one)
    (error : Γ ⊢[PRAAx] distanceBounded (qmul g (qmul l m)) (qmul g g) E F)
    (paid : Γ ⊢[PRAAx] le ((P+one)*(B*B)*E) F) :
    Γ ⊢[PRAAx] lower l P ((P+one)*B*A) := by
  let v := qmul l m
  let diff := qsub v g
  let D := (P+one)*B
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hB] using [D]
  have write : Γ ⊢[PRAAx] qsub (qmul g v) (qmul g g) ≐ qmul diff g :=
    (multiplication_difference g v g).eqTrans (qmul_commutative g diff)
  have raw := cancel_bounded_product diff g E F B (qsub_canonical v g) hF hB gamma
    (bound_congr write (.eqRefl _) (.eqRefl _) error)
  have close : Γ ⊢[PRAAx] distanceBounded v g one D := by
    apply bounded_radius_mono diff (E*B) F one D hF hD ?_ raw
    exact le_congr (by unfold D; ipra_ring) (one_mul F).eqSymm paid
  have raised : Γ ⊢[PRAAx] lower g (P+one) D :=
    lower_mono g one B (P+one) D hB hD (le_congr (.eqRefl _) (one_mul D).eqSymm (le_refl D)) gamma
  have product := lower_after_error g v P one D (le_refl one) hD raised
    (distance_symmetric v g one D hD close)
  exact lower_congr (.eqRefl _) (Common.mul_one_right P) (.eqRefl _)
    (fractional_factor_lower l m P D A one hD hA (le_refl one) product mollifier)

theorem mollifier_margin (g l m B A E F : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F)
    (gamma : Γ ⊢[PRAAx] lower g one B) (mollifier : Γ ⊢[PRAAx] bounded m A one)
    (error : Γ ⊢[PRAAx] distanceBounded (qmul g (qmul l m)) (qmul g g) E F)
    (paid : Γ ⊢[PRAAx] le (two*(B*B)*E) F) :
    Γ ⊢[PRAAx] lower l one (two*B*A) := by
  have paid' : Γ ⊢[PRAAx] le ((one+one)*(B*B)*E) F :=
    le_congr (by ipra_ring) (.eqRefl _) paid
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (mollifier_margin_ratio g l m B A E F one hB hA hF gamma mollifier error paid')

/-- The numerical report threshold pays the primitive margin at each
width once the finite product approximation and mollifier estimates hold. -/
theorem margin_of_threshold (g l m h R : PTm n)
    (threshold : Γ ⊢[PRAAx] le (num 50*pw two (two*gammaExponent h)) R)
    (gamma : Γ ⊢[PRAAx] lower g one (pw two (gammaExponent h)))
    (mollifier : Γ ⊢[PRAAx] bounded m (R+num 3) one)
    (error : Γ ⊢[PRAAx] distanceBounded (qmul g (qmul l m)) (qmul g g) (num 25) R) :
    Γ ⊢[PRAAx] lower l one (two*pw two (gammaExponent h)*(R+num 3)) := by
  let B := pw two (gammaExponent h)
  have hB : Γ ⊢[PRAAx] le one B := by ipra_pos using [B]
  have hA : Γ ⊢[PRAAx] le one (R+num 3) := by ipra_pos
  have hR : Γ ⊢[PRAAx] le one R := le_trans (by ipra_pos) threshold
  have square := Common.pw_double (Γ := Γ) two (gammaExponent h)
  have paid : Γ ⊢[PRAAx] le (two*(B*B)*num 25) R :=
    le_congr ((congrMul (.eqRefl (num 50)) square).eqTrans (by unfold B; ipra_ring)) (.eqRefl _) threshold
  exact mollifier_margin g l m B (R+num 3) (num 25) R hB hA hR gamma mollifier error paid

#print axioms mollifier_margin_ratio
#print axioms mollifier_margin
#print axioms margin_of_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaMollifierMargin
