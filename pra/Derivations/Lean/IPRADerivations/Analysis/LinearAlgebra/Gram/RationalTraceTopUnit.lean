import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairIndex

/-! # Unimodularity of the last coefficient in a product basis -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply subst_natCode)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockRank (absolute_power)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr)
open RationalKroneckerProduct (matKron determinant_matKron)
open RationalMatrixAlgebra (matEq determinant_congr_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F G h k : PTm n}

/-- A power basis suffices, but a tensor product of power bases also works. -/
def unitTop (E h : PTm n) :=
  rationalEq (scalarAbs (determinant (coefficientPair E (pred h) h) h)) (natCode one)

ipra_subst unitTop [subst_rationalEq,subst_scalarAbs,subst_determinant,subst_coefficientPair,
  subst_natCode]

theorem power_top (pow : Γ ⊢[PRAAx] powerBasis E h) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] unitTop E h :=
  power_unit pow (Common.pos_of_one_le hh)

theorem tensor_unit {A B : PTm n}
    (a : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant A h)) (natCode one))
    (b : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant B k)) (natCode one)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (matKron A B h h k k) (h*k))) (natCode one) := by
  refine rationalEq_trans (abs_congr (determinant_matKron A B h k))
    (rationalEq_trans (abs_mul _ _) ?_)
  refine rationalEq_trans (rationalEq_multiply_congr (absolute_power k a) (absolute_power h b)) ?_
  exact rationalEq_of_eq ((natCode_multiply _ _).eqTrans (natCode_congr
    ((congrMul (pw_base_one k) (pw_base_one h)).eqTrans (one_mul one))))

theorem unitTop_of_tensor (a : Γ ⊢[PRAAx] unitTop E h) (b : Γ ⊢[PRAAx] unitTop F k)
    (eq : Γ ⊢[PRAAx] matEq (coefficientPair G (pred (h*k)) (h*k))
      (matKron (coefficientPair E (pred h) h) (coefficientPair F (pred k) k) h h k k) (h*k) (h*k)) :
    Γ ⊢[PRAAx] unitTop G (h*k) :=
  rationalEq_trans (abs_congr (determinant_congr_matEq _ _ _ eq)) (tensor_unit a b)

#print axioms power_top
#print axioms tensor_unit
#print axioms unitTop_of_tensor

end LeanProofs.IPRA.Analysis.RationalMetricGraph
