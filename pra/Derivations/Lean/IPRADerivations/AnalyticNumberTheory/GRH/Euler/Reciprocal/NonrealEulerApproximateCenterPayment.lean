import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerCenterPayment
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-! The nonreal center payment with a finite error in the Euler product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerApproximateCenterPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical positive_product qmul qmul_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_to_cleared lower_from_representation product_lower)
open GaussianRationalMetric (bounded bounded_of_cleared bounded_to_cleared distanceBounded
  squaredTolerance squared_tolerance_represents comparison_of_cleared)
open GaussianRationalReciprocal (power qone bounded_product_one)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natural_point_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open NonrealEulerCenterPayment (center_lower eulerCombination requiredDenominator cubeScale cube_scale_pays)
open ComplexLogarithmRemainder (normSq normSq_mul normSq_scale normSq_one scale oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem point_norm (t : PTm n) : Γ ⊢[PRAAx] normSq (scale t oneCode) ≐ t*t :=
  (normSq_scale t _).eqTrans ((congrMul (.eqRefl _) normSq_one).eqTrans (by ipra_ring))

private theorem point_lower (t : PTm n) : Γ ⊢[PRAAx] lower (naturalPoint t) t one :=
  lower_from_representation _ _ _ _ _ (le_refl one) (le_refl one) (natural_point_represents t)
    (le_congr (by ipra_ring) (((congrMul (.eqRefl _) (point_norm t)).eqTrans (by ipra_ring)).eqSymm)
      (le_refl (t*t)))

private theorem point_upper (t : PTm n) : Γ ⊢[PRAAx] bounded (naturalPoint t) t one :=
  bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one) (natural_point_represents t)
    (le_congr (((congrMul (.eqRefl _) (point_norm t)).eqTrans (by ipra_ring)).eqSymm)
      (by ipra_ring) (le_refl (t*t)))

private theorem squared_radius_rescale (A D E C : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] le (E*E*(A*A)) (C*C*(D*D))) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance A D) (squaredTolerance C E) :=
  comparison_of_cleared _ _ _ _ _ _ (positive_product D D hD hD) (positive_product E E hE hE)
    (squared_tolerance_represents A D hD) (squared_tolerance_represents C E hE) h

private theorem lower_cancel_scale (z A B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C)
    (h : Γ ⊢[PRAAx] lower z (C*A) (C*B)) : Γ ⊢[PRAAx] lower z A B :=
  RationalArgmin.transitive
    (squared_radius_rescale A B (C*B) (C*A) hB (positive_product C B hC hB)
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl ((C*C)*(A*A)*(B*B)))))
    h

/-- An upper bound for a factor transfers the product's lower bound back
to the other factor. -/
theorem lower_of_bounded_factor (p q A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (hValue : Γ ⊢[PRAAx] lower (qmul p q) A B) (hFactor : Γ ⊢[PRAAx] bounded q C D) :
    Γ ⊢[PRAAx] lower p (A*D) (B*C) := by
  let u := rawGaussian p
  let v := rawGaussian q
  let S := rawDen p
  let T := rawDen q
  have hS : Γ ⊢[PRAAx] le one S := raw_den_positive p
  have hT : Γ ⊢[PRAAx] le one T := raw_den_positive q
  have frac := qmul_represents p q u v S T hS hT (raw_represents p) (raw_represents q)
  have p1 : Γ ⊢[PRAAx] le (A*A*((S*T)*(S*T))) (B*B*(normSq u*normSq v)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (normSq_mul u v))
      (lower_to_cleared _ _ _ _ _ (positive_product _ _ hS hT) hB frac hValue)
  have p2 : Γ ⊢[PRAAx] le ((D*D)*normSq v) ((C*C)*(T*T)) :=
    bounded_to_cleared q v T C D hT hD (raw_represents q) hFactor
  have clear : Γ ⊢[PRAAx] le ((T*T)*((A*D)*(A*D)*(S*S))) ((T*T)*((B*C)*(B*C)*normSq u)) := by
    ipra_le 𝔞(D*D)*sl p1 + 𝔞(B*B*normSq u)*sl p2
  exact lower_from_representation p u S _ _ hS (positive_product _ _ hB hC) (raw_represents p)
    (Common.mul_cancel_le (positive_product _ _ hT hT) clear)

/-- A product within a quarter of one and a second factor of norm at
most 3/2 force the first factor to have norm at least one half. -/
theorem approximate_inverse_lower (z w : PTm n)
    (hw : Γ ⊢[PRAAx] bounded w (num 3) two)
    (hUnit : Γ ⊢[PRAAx] distanceBounded (qmul z w) qone one (num 4)) :
    Γ ⊢[PRAAx] lower z one two := by
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have h3 : Γ ⊢[PRAAx] le one (num 3 : PTm n) := Common.one_le_succ two
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have unitLower : Γ ⊢[PRAAx] lower (qone : PTm n) (num 3+one) (num 4) :=
    RationalArgmin.transitive
      (squared_radius_rescale (num 3+one) (num 4) one one h4 (le_refl one)
        (le_congr (by ipra_ring) (by ipra_ring) (le_refl (num 16))))
      (lower_congr natural_point_one (.eqRefl _) (.eqRefl _) (point_lower one))
  have near := distance_symmetric _ _ _ _ h4 hUnit
  have product := GaussianRationalLowerWithError.lower_after_error qone (qmul z w) (num 3) one (num 4)
    (le_refl one) h4 unitLower near
  have zLower := lower_of_bounded_factor z w (num 3) (num 4) (num 3) two h4 h3 h2 product hw
  exact lower_cancel_scale z one two (num 6) h2 (Common.one_le_succ (num 5))
    (lower_congr (.eqRefl _) (by ipra_ring) (by ipra_ring) zLower)

/-- The strict center budget can use a finite lower bound 1/B for the
actual product. C accounts for the available principal estimate 2CE. -/
theorem center_lower_with_slack (p shifted square center E C L M B : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le one C) (hB : Γ ⊢[PRAAx] le one B)
    (hCenter : Γ ⊢[PRAAx] canonical center) (hShift : Γ ⊢[PRAAx] canonical shifted)
    (hPrincipal : Γ ⊢[PRAAx] bounded p (two*(C*E)) one)
    (hSquare : Γ ⊢[PRAAx] bounded square M one)
    (hNear : Γ ⊢[PRAAx] distanceBounded shifted center L E)
    (hEuler : Γ ⊢[PRAAx] lower (eulerCombination p shifted square) one B)
    (hPay : Γ ⊢[PRAAx] lt (requiredDenominator (C*L) (M*B)) E) :
    Γ ⊢[PRAAx] lower center L E := by
  let b := naturalPoint B
  let s := qmul square b
  have hCE : Γ ⊢[PRAAx] le one (C*E) := positive_product _ _ hC hE
  have close : Γ ⊢[PRAAx] distanceBounded shifted center (C*L) (C*E) :=
    distance_radius_mono _ _ _ _ _ _ hE hCE
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl (C*(E*L)))) hNear
  have forth : Γ ⊢[PRAAx]
      qmul (eulerCombination p shifted square) b ≐ eulerCombination p shifted s :=
    (qmul_associative (power p (num 3)) (qmul (power shifted (num 4)) square) b).eqTrans
      (qmul_congr (.eqRefl _) (qmul_associative _ _ _))
  have prod := product_lower _ _ one B B one hB (le_refl one) hEuler (point_lower B)
  have euler : Γ ⊢[PRAAx] lower (eulerCombination p shifted s) one one :=
    lower_cancel_scale _ _ _ B (le_refl one) hB
      (lower_congr forth (by ipra_ring) (.eqRefl _) prod)
  have pay : Γ ⊢[PRAAx] lt (requiredDenominator (C*L) (M*B)) (C*E) :=
    lt_of_lt_of_le hPay (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hC))
  exact lower_cancel_scale center L E C hE hC
    (center_lower p shifted s center (C*E) (C*L) (M*B) hCE hCenter hShift hPrincipal
      (bounded_product_one hSquare (point_upper B)) close euler pay)

/-- Denominator of the explicit rational shift used for the finite product
with the allowed error. -/
def shiftDenominator (C L M : PTm n) : PTm n := pw (cubeScale (C*L) (M*two)) (num 3)

/-- The finite inverse product can be checked with a quarter error at
the shift 1/E, using an explicit E that pays both near-center estimates. -/
theorem approximate_euler_center_lower (p shifted square center inverse C L M : PTm n)
    (hC : Γ ⊢[PRAAx] le one C)
    (hCenter : Γ ⊢[PRAAx] canonical center) (hShift : Γ ⊢[PRAAx] canonical shifted)
    (hPrincipal : Γ ⊢[PRAAx] bounded p (two*(C*shiftDenominator C L M)) one)
    (hSquare : Γ ⊢[PRAAx] bounded square M one)
    (hNear : Γ ⊢[PRAAx] distanceBounded shifted center L (shiftDenominator C L M))
    (hInverse : Γ ⊢[PRAAx] bounded inverse (num 3) two)
    (hUnit : Γ ⊢[PRAAx] distanceBounded (qmul (eulerCombination p shifted square) inverse) qone one (num 4)) :
    Γ ⊢[PRAAx] lower center L (shiftDenominator C L M) :=
  center_lower_with_slack p shifted square center (shiftDenominator C L M) C L M two
    (pw_one_le (Common.one_le_succ _) _) hC (Common.one_le_succ one)
    hCenter hShift hPrincipal hSquare hNear
    (approximate_inverse_lower _ _ hInverse hUnit) (cube_scale_pays _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerApproximateCenterPayment
