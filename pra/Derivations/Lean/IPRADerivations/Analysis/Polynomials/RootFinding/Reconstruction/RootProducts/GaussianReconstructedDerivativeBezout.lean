import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructedRootSeparation
import IPRADerivations.Analysis.Names.Arithmetic.GaussianBoundedInverseApartness
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # A paid Bézout identity gives a floor for the reconstructed derivative -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianReconstructedDerivativeBezout

open_ipra
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd qmul qmul_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qadd_sub_cancel qsub_congr)
open GaussianReconstructedRootSeparation (lower_of_bounded_cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a sample with paid polynomial residual and derivative error,
the original Bézout identity gives a lower bound on the replacement
derivative. Both errors are at the same chosen positive denominator. -/
theorem derivative_floor_from_bezout (a b value original observed A B E F D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (ha : Γ ⊢[PRAAx] bounded a A one) (hb : Γ ⊢[PRAAx] bounded b B one)
    (hValue : Γ ⊢[PRAAx] bounded value E D)
    (hDerivative : Γ ⊢[PRAAx] distanceBounded observed original F D)
    (bezout : Γ ⊢[PRAAx] qadd (qmul a value) (qmul b original) ≐ qone)
    (pay : Γ ⊢[PRAAx] le (two*(B*F+E*A)) D) :
    Γ ⊢[PRAAx] lower observed one (two*B) := by
  let x := qmul a value
  let y := qmul b original
  let z := qmul b observed
  have xe : Γ ⊢[PRAAx] bounded x (E*A) D :=
    bound_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) (bounded_product_one_right hD hValue ha)
  have old : Γ ⊢[PRAAx] distanceBounded qone y (E*A) D :=
    bound_congr ((qsub_congr (bezout.eqSymm.eqTrans (GaussianRationalLinearProduct.qadd_commutative _ _))
      (.eqRefl y)).eqTrans (qadd_sub_cancel y x (qmul_canonical _ _))).eqSymm (.eqRefl _) (.eqRefl _) xe
  have err := distance_mul_left_one hD hb hDerivative
  have near := distance_triangle_same z y qone (B*F) (E*A) D hD err (distance_symmetric _ _ _ _ hD old)
  have pay' : Γ ⊢[PRAAx] le ((B*F+E*A)*two) (one*D) :=
    le_congr (mul_comm _ _) (one_mul D).eqSymm pay
  have inside := distance_radius_mono z qone (B*F+E*A) D one two hD Common.one_le_two pay' near
  have positive := GaussianBoundedInverseApartness.lower_near_one z inside
  exact lower_of_bounded_cofactor observed b two B Common.one_le_two hB
    (lower_congr (qmul_commutative _ _) (.eqRefl _) (.eqRefl _) positive) hb

end LeanProofs.IPRA.Analysis.GaussianReconstructedDerivativeBezout
