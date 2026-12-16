import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionSpecial
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionLevel

/-! # A change of level transformations stays at that level -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U V X Y A B W M q t : PTm n}

open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_refl rationalEq_multiply_congr
  rationalEq_recode multiply_one_left rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBlocks (integer_mul integer_add integer_neg)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)
open RationalMatrixTraceAndProjectors (metricGram matSub subst_matSub)

def transitionStep (U A B q : PTm n) :=
  matMul (ratInv U q) (matSub B A q q) q q q

ipra_subst transitionStep [subst_matMul,subst_ratInv,subst_matSub]

theorem transition_det (l : Γ ⊢[PRAAx] special W U A M q) (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] rationalEq (determinant (transition U V q) q) scalarOne := by
  let X := transition U V q
  have e := transition_right V (special_nonzero l)
  have eq := rationalEq_trans (determinant_matMul U X q)
    (rationalEq_trans (rationalEq_multiply_congr l.andE₂.andE₂.andE₁ (rationalEq_refl _))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _)))
  exact rationalEq_trans (rationalEq_symm eq)
    (rationalEq_trans (determinant_congr_matEq _ _ q e) r.andE₂.andE₂.andE₁)

theorem transition_metric (l : Γ ⊢[PRAAx] special W U A M q) (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] matEq (metricGram W (transition U V q) q q) W q q := by
  let X := transition U V q
  have e := transition_right V (special_nonzero l)
  refine matEq_trans (matEq_symm (metricGram_congr_matEq l.andE₂.andE₂.andE₂ (matEq_refl X q q))) ?_
  exact matEq_trans (matEq_symm (metricGram_right_factor W U X q q q))
    (matEq_trans (metricGram_congr_matEq (matEq_refl W q q) e) r.andE₂.andE₂.andE₂)

theorem special_transition (l : Γ ⊢[PRAAx] special W U A M q) (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] special W (transition U V q) (transitionStep U A B q) M q := by
  have inv := ratInv_mul_left U q (special_nonzero l)
  have dif := integer_add r.andE₁ (integer_neg l.andE₁)
  exact .andI (integer_mul (special_inverse_integral l) dif)
    (.andI (level_cancel U V _ inv (level_difference r l)) (.andI (transition_det l r) (transition_metric l r)))

#print axioms special_transition

end LeanProofs.IPRA.Analysis.RationalSplitColumn
