import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerMap

/-! # Determinant, metric and fixed columns under composition -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_of_eq
  multiply_one_left rationalEq_recode)
open RationalGaussianEmbedding (scalarOne)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W U V A B M q X s : PTm n}

theorem special_invariants (l : Γ ⊢[PRAAx] special W U A M q)
    (r : Γ ⊢[PRAAx] special W V B M q) :
    Γ ⊢[PRAAx] rationalEq (determinant (matMul U V q q q) q) scalarOne ⋏
      matEq (metricGram W (matMul U V q q q) q q) W q q := by
  have lu := l.andE₂.andE₂
  have rv := r.andE₂.andE₂
  refine .andI (rationalEq_trans (determinant_matMul U V q) ?_) ?_
  · exact rationalEq_trans (rationalEq_multiply_congr lu.andE₁ rv.andE₁)
      (rationalEq_trans (rationalEq_of_eq (multiply_one_left scalarOne)) (rationalEq_recode _))
  exact matEq_trans (metricGram_right_factor W U V q q q)
    (matEq_trans (metricGram_congr_matEq lu.andE₂ (matEq_refl V q q)) rv.andE₂)

theorem fixed_product (l : Γ ⊢[PRAAx] matEq (matMul U X q q s) X q s)
    (r : Γ ⊢[PRAAx] matEq (matMul V X q q s) X q s) :
    Γ ⊢[PRAAx] matEq (matMul (matMul U V q q q) X q q s) X q s :=
  matEq_trans (matMul_assoc U V X q q q s) (matEq_trans (matMul_congr_right U q q s r) l)

#print axioms special_invariants
#print axioms fixed_product

end LeanProofs.IPRA.Analysis.RationalSplitColumn
