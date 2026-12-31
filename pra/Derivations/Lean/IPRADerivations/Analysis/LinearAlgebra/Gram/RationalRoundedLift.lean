import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectionError
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRoundedFactor
import IPRADerivations.Analysis.RationalArithmetic.Grids.RationalIntegerFloor

/-! # Lifting an integral approximation from the projected lattice

Lift the reduced column through the integral section, then round the
coefficient of the residual along v. The cost of this lift is at most
the old cost plus vᵀGv. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectionDual

open_ipra
open GaussianRationalSyntheticBounds (add_monotone natCode natCode_add)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDivision (rationalEq_add_congr rationalEq_refl)
open RationalGaugeMinimum (shortVector short_vector)
open RationalIntegerFloor (floor subst_floor square_bound)
open RationalIntegralBlocks (integerRect integer_add integer_mul)
open RationalIntegralProjection (rank subst_rank)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_eq_mul_right)
open RationalMatrixTraceAndProjectors (metricComplementProjector subst_metricComplementProjector
  matSub subst_matSub matSub_congr_matEq)
open RationalOrderLaws (rationalLE_of_rationalEq)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec)
open RationalSingleBlock (single subst_single single_integral)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G v m z C B : PTm n}

def roundedLift (G v m x z : PTm n) :=
  let P := metricComplementProjector G v m one
  let w := matMul (lift P m) z m (rank P m m) one
  let a := floor (coefficient G v (matSub x w m one) m)
  matAdd w (matMul v (single a) m one one) m one

ipra_subst roundedLift [subst_metricComplementProjector,subst_matMul,subst_lift,subst_rank,
  subst_floor,subst_coefficient,subst_matSub,subst_matAdd,subst_single]

theorem rounded_integral (x : PTm n) (iv : Γ ⊢[PRAAx] integerRect v m one)
    (iz : Γ ⊢[PRAAx] integerRect z (rank (metricComplementProjector G v m one) m m) one) :
    Γ ⊢[PRAAx] integerRect (roundedLift G v m x z) m one :=
  integer_add (lift_integer iz) (integer_mul iv (single_integral (RationalIntegerFloor.integral _)))

private theorem shifted (x w v a m : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matSub x w m one) (scaleMat a v m one) m one)
      (matSub x (matAdd w (matMul v (single a) m one one) m one) m one) m one := by
  refine matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (scaleMat_eq_mul_right a v m one)) ?_
  unfold single
  ipra_mat_expr

theorem rounded_error (x z : PTm n) (sg : Γ ⊢[PRAAx] symmetric G m)
    (pg : Γ ⊢[PRAAx] positivePivots G m) (live : Γ ⊢[PRAAx] neg (vecZero v m)) :
    let P := metricComplementProjector G v m one
    let q := rank P m m
    let u := matSub (matMul (rows P m) x q m one) z q one
    Γ ⊢[PRAAx] rationalLE (quadForm G (matSub x (roundedLift G v m x z) m one) m)
      (add (quadForm G v m) (quadForm (reduced G P m) u q)) := by
  intro P q u
  let w := matMul (lift P m) z m q one
  let y := matSub x w m one
  let c := coefficient G v y m
  exact rationalLE_of_rationalEq (quadForm_congr_vec (shifted x w v (floor c) m))
    (rationalEq_add_congr (rationalEq_refl _) (projected_error G P m x z))
    (error_le y (floor c) sg pg live (square_bound c))

/-- The reduced approximation may have any cost bound B. -/
theorem round_step (x : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] le one C)
    (g : Γ ⊢[PRAAx] metric G m C)
    (smaller : let P := metricComplementProjector G (shortVector G m) m one
      let q := rank P m m
      let u := matSub (matMul (rows P m) x q m one) z q one
      Γ ⊢[PRAAx] integerRect z q one ⋏ rationalLE (quadForm (reduced G P m) u q) (natCode B)) :
    let w := roundedLift G (shortVector G m) m x z
    Γ ⊢[PRAAx] integerRect w m one ⋏
      rationalLE (quadForm G (matSub x w m one) m) (natCode (num 4*(m*C)+B)) := by
  have hv := short_vector hm hc g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂
  refine .andI (rounded_integral x hv.andE₁ smaller.andE₁) ?_
  refine transitive (rounded_error x z g.andE₁ g.andE₂.andE₁ hv.andE₂.andE₁) ?_
  exact rationalLE_congr (.eqRefl _) (natCode_add _ _)
    (add_monotone _ _ _ _ hv.andE₂.andE₂ smaller.andE₂)

#print axioms subst_roundedLift
#print axioms rounded_integral
#print axioms rounded_error
#print axioms round_step

end LeanProofs.IPRA.Analysis.RationalProjectionDual
