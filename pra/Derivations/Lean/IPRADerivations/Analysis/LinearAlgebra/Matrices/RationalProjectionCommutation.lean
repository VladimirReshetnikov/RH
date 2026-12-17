import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionProduct

/-! # A preserved matrix commutes with a projection from the moment test

The test expresses the complementary projection as a weighted sum
of translations. Any matrix commuting with the translations commutes
with the sum and therefore with the projection. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7700

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalCyclicAction (commutes subst_commutes commute_add commute_zero)
open RationalDivision (rationalEq_refl)
open RationalGreedySubspaceSelection (matSum_zero matSum_succ subst_matSum)
open RationalIndependentColumns (commute_complement complement)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalLocalTiltingDescent (matSub_sub_cancel)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C m : PTm n}

namespace RationalCyclicAction

theorem commute_congr (eq : Γ ⊢[PRAAx] matEq B C m m) (h : Γ ⊢[PRAAx] commutes A C m) :
    Γ ⊢[PRAAx] commutes A B m :=
  matEq_trans (matMul_congr_right A m m m eq)
    (matEq_trans h (matEq_symm (matMul_congr_left A m m m eq)))

theorem commute_scale (s : PTm n) (h : Γ ⊢[PRAAx] commutes A B m) :
    Γ ⊢[PRAAx] commutes A (scaleMat s B m m) m :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) h)
      (matEq_symm (scaleMat_mul_right _ _ _ _ _ _)))

theorem commute_of_complement (h : Γ ⊢[PRAAx] commutes A (complement B m) m) :
    Γ ⊢[PRAAx] commutes A B m :=
  commute_congr (matEq_symm (matSub_sub_cancel (identityMat m) B m m)) (commute_complement h)

end RationalCyclicAction

namespace RationalProjectedEnergy

open RationalCyclicAction (commute_congr commute_scale commute_of_complement)

variable {U : PTm 2} {N y : PTm n}

theorem commute_weighted (c : PTm 2) (w : PTm n) (h : Γ ⊢[PRAAx] preserves U A N m y) :
    Γ ⊢[PRAAx] commutes A (weighted c U N w y m) m := by
  unfold weighted
  ipra_binduct_upto N using [subst_commutes,subst_matSum,subst_data]
  · exact commute_congr (matSum_zero _ _ _) (commute_zero _ _)
  · ipra_step [ih,hi] with [h] using [subst_preserves,subst_commutes,subst_matSum,subst_data]
    refine commute_congr (matSum_succ _ _ _ _) (commute_add ih ?_)
    ipra_rw [weighted_at c U _ _ _ _] using [subst_commutes]
    exact commute_scale _ (preserves_at h hi)

theorem ProjectionData.commute_of_estimates {D : ProjectionData n} {G H X s b : PTm n}
    (h : Γ ⊢[PRAAx] preserves U A N m y)
    (test : Γ ⊢[PRAAx] D.estimates U G H B X m s b N y) :
    Γ ⊢[PRAAx] matEq (matMul A B m m m) (matMul B A m m m) m m :=
  commute_of_complement (commute_congr test.andE₂.andE₁ (commute_weighted D.coeff D.coeffArg h))

#print axioms commute_weighted
#print axioms ProjectionData.commute_of_estimates

end RationalProjectedEnergy

end LeanProofs.IPRA.Analysis
