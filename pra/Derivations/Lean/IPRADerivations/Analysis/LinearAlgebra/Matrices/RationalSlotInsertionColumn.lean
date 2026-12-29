import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorStandardColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotInsertion

/-! # Reading columns of a tensor insertion

Inserting one standard column gives a standard column of the full
tensor product. The two outside coordinates stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 21200

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra


open RationalKroneckerProduct (matKron lt_factor_right)
open RationalMatrixAlgebra
open RationalMetricGraph (tensor_column tensor_vectors)
open RationalOrthogonalBasis (subMat_full)
open RationalStarAlgebraTraceForm (stdCol colOfMat subst_colOfMat matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m r t i : PTm n}

theorem tensor_column_pair (X Y c d : PTm n)
    (hr : Γ ⊢[PRAAx] lt r a) (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] matEq (colOfMat (matKron X Y c a d b) (r*b+t) (c*d))
      (matKron (colOfMat X r c) (colOfMat Y t d) c one d one) (c*d) one := by
  have hi := Order.mul_add_lt_mul hr ht
  have qr := BlockSum.qr_block (i := r) (lt_factor_right hi) ht
  have e := tensor_column X Y c d hi
  ipra_rw [qr.andE₁,qr.andE₂] at e using [subst_matEq,RationalKroneckerProduct.subst_matKron,subst_colOfMat]
  exact e

theorem slotInsertion_column (hr : Γ ⊢[PRAAx] lt r a) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] matEq (colOfMat (slotInsertion a m b r t) i (a*(m*b)))
      (stdCol (a*(m*b)) (r*(m*b)+(i*b+t))) (a*(m*b)) one := by
  have k := tensor_column_pair (identityMat m) (stdCol b t) m b hi (le_refl one)
  ipra_rw [Common.mul_one_right i,add_zero i] at k using [subst_matEq,subst_colOfMat]
  have l := matEq_trans k (tensor_vectors (matEq_refl _ _ _) (subMat_full (stdCol b t) b one))
  have q := tensor_column_pair (stdCol a r) (matKron (identityMat m) (stdCol b t) m m b one)
    a (m*b) (le_refl one) hi
  ipra_rw [zero_mul m,zero_add i] at q using [subst_matEq,subst_colOfMat]
  exact ipra_chain matEq_trans [q, tensor_vectors (subMat_full (stdCol a r) a one)
    (matEq_trans l (matKron_stdCol hi ht)), matKron_stdCol hr (Order.mul_add_lt_mul hi ht)]

theorem slotInsertion_stdCol (hr : Γ ⊢[PRAAx] lt r a) (hi : Γ ⊢[PRAAx] lt i m)
    (ht : Γ ⊢[PRAAx] lt t b) :
    Γ ⊢[PRAAx] matEq (matMul (slotInsertion a m b r t) (stdCol m i) (a*(m*b)) m one)
      (stdCol (a*(m*b)) (r*(m*b)+(i*b+t))) (a*(m*b)) one :=
  matEq_trans (matMul_stdCol _ _ _ _ hi) (slotInsertion_column hr hi ht)

#print axioms tensor_column_pair
#print axioms slotInsertion_column
#print axioms slotInsertion_stdCol

end LeanProofs.IPRA.Analysis.RationalTensorPower
