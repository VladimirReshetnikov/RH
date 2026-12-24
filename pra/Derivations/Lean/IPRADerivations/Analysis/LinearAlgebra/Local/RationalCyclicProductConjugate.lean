import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProductAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # Norm invariance under a periodic action

An integral matrix of positive period has absolute determinant one.
Taking absolute determinants of the intertwining identity then
removes the action from the norm of each integral column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCosetCode (weight_factor weight_id weight_mul)
open RationalCyclicAction (power subst_power power_succ)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_power integer_identity integer_mul integer_regular)
open RationalIntegralRepresentation (orderData norm)
open RationalMatrixAlgebra (matEq matEq_of_eq matEq_trans matEq_symm matMul identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D S N X : PTm n}

theorem period_weight (is' : Γ ⊢[PRAAx] integerRect S d d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] weight S d ≐ one := by
  have step : Γ ⊢[PRAAx] power S d N ≐ power S d (succ (pred N)) := by
    ipra_rw [← Common.pos_of_one_le hn] using [subst_power]
  have inv := matEq_trans (matEq_symm (matEq_of_eq (step.eqTrans (power_succ S d (pred N))))) period
  have eq := (weight_factor is' (integer_power (pred N) is') (integer_identity d) inv).eqTrans
    (weight_id d)
  exact dvd_antisymm (dvd_of_multiple eq.eqSymm) (dvd_of_multiple (one_mul _).eqSymm)

theorem conjugate_norm (ord : Γ ⊢[PRAAx] orderData E e d D)
    (is' : Γ ⊢[PRAAx] integerRect S d d) (act : Γ ⊢[PRAAx] respects E S d)
    (hn : Γ ⊢[PRAAx] le one N)
    (period : Γ ⊢[PRAAx] matEq (power S d N) (identityMat d) d d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] norm E d (matMul S X d d one) ≐ norm E d X := by
  have unit := period_weight is' hn period
  have base := ord.andE₂.andE₁
  have reg := integer_regular base ix
  have eq := weight_factor (integer_regular base (integer_mul is' ix)) is'
    (integer_mul is' reg) (respects_matrix ord.andE₁.andE₁ act X)
  exact ipra_chain [← Common.mul_one_right (norm E d (matMul S X d d one)),
    congrMul (.eqRefl _) unit.eqSymm,eq,← weight_mul is' reg,
    congrMul unit (.eqRefl _),one_mul _]

#print axioms period_weight
#print axioms conjugate_norm

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
