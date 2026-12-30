import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # Summing Gaussian bounds relative to one reference value

For a common scale L and point y, the inequalities L |fᵢ| ≤ gᵢ |y|
give L |∑ fᵢ| ≤ (∑ gᵢ) |y|. The scale or reference value may vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open ComplexLogarithmRemainder (normSq_zero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qzero zero_represents)
open GaussianRationalL1 (raw_den_positive raw_represents)
open GaussianRationalRelativeTwoTerm (relative_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem relative_qzero (L y : PTm n) : Γ ⊢[PRAAx] relative qzero zero L y := by
  refine from_representations _ _ _ _ _ _ _ _ (le_refl one) (raw_den_positive y)
    (zero_represents one) (raw_represents y) ?_
  ipra_rw [normSq_zero,mul_zero,zero_mul] using [subst_le]
  exact zero_le _

theorem sum_relative (f g : PTm 2) (N x L y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      relative (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift x))
        (Syn.shift L) (Syn.shift y))) :
    Γ ⊢[PRAAx] relative (sum f N x) (ap2 (sumF g) N x) L y := by
  ipra_induct_upto N (le_QF _ _) using [subst_relative,subst_sum,subst_ap2]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,sum_zero] using [subst_relative]
    exact relative_qzero _ _
  · ipra_rw [GaussianRationalFiniteSum.sum_succ,sum_succ'] using [subst_relative]
    exact relative_add _ _ _ _ _ _ Prf.hyp1 h.atBoundedStep

#print axioms relative_qzero
#print axioms sum_relative

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
