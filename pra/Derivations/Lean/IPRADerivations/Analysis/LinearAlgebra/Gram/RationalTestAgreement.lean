import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderShift

/-! # Changing the lower block of tests on an equalizer -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSelectedTests

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_right matAdd_comm
  zeroMat matMul_zero_right matMul_zero_left matMul_vcat_left matEq_vcatMat)
open RationalBorderMetric (add_vcat)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matMul_sub_right matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G G' K U V X a b p e : PTm n}

theorem agreement
    (eq : Γ ⊢[PRAAx] matEq G' (matAdd G (matMul K (matSub U V b a) e b a) e a) e a)
    (ker : Γ ⊢[PRAAx] matEq (matMul (matSub U V b a) X b a p) (zeroMat b p) b p) :
    Γ ⊢[PRAAx] matEq (matMul G' X e a p) (matMul G X e a p) e p := by
  have vanish := matEq_trans (matMul_assoc K _ X e b a p)
    (matEq_trans (matMul_congr_right K e b p ker) (matMul_zero_right e b p K))
  refine matEq_trans (matMul_congr_left X e a p eq) (matEq_trans (matMul_add_left G _ X e a p) ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ e p) vanish) (matAdd_zero_right _ e p)

theorem stacked (T L U V r s b a : PTm n) :
    Γ ⊢[PRAAx] matEq (vcatMat T (matMul L U s b a) r s a)
      (matAdd (vcatMat T (matMul L V s b a) r s a)
        (matMul (vcatMat (zeroMat r b) L r s b) (matSub U V b a) (r+s) b a) (r+s) a) (r+s) a := by
  have expand := matEq_trans (matMul_vcat_left (Γ := Γ) (zeroMat r b) L (matSub U V b a) r s b a)
    (matEq_vcatMat (matMul_zero_left r b a _) (matMul_sub_right L U V s b a))
  refine matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl _ (r+s) a) expand)
    (matEq_trans (add_vcat _ _ _ _ r s a) ?_))
  exact matEq_vcatMat (matAdd_zero_right T r a)
    (matEq_trans (matAdd_comm _ _ s a) (matAdd_sub_cancel _ _ s a))

#print axioms agreement
#print axioms stacked

end LeanProofs.IPRA.Analysis.RationalSelectedTests
