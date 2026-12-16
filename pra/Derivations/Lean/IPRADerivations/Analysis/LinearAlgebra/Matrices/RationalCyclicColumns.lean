import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound

/-! # Column caps for the cyclic difference product -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIndependentColumns (gram_product difference_length columnCap subst_columnCap column_cap_at column_mul)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm bilinearForm_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec subst_colVec colVec_congr_matEq rationalLE_of_rationalEq
  rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalArgmin (rationalEq rationalLE subst_rationalLE)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode multiply_one_right)
open RationalArithmetic (multiply add subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_add)
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

theorem standard_column (U N m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] matEq (matMul U (colVec (identityMat m) m j) N m one) (colVec U N j) N one :=
  matEq_trans (column_mul _ _ _ _ _ _ hj) (colVec_congr_matEq (matMul_id_right _ _ _) hj)

theorem product_cap (G U T N m f a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G N) (piv : Γ ⊢[PRAAx] positivePivots G N)
    (e : Γ ⊢[PRAAx] commuting T m f) (iso : Γ ⊢[PRAAx] invariantFamily G U T N m f)
    (cap : Γ ⊢[PRAAx] columnCap G U N m a) :
    Γ ⊢[PRAAx] columnCap G (matMul U (product T m f) N m m) N m (bound a f) := by
  unfold columnCap
  ipra_enter [hj] with [sym,piv,e,iso,cap] using
    [subst_symmetric,subst_positivePivots,subst_commuting,subst_invariantFamily,subst_columnCap,
      subst_rationalLE,subst_quadForm,subst_colVec,subst_matMul,subst_product,subst_bound]
  ipra_scope j sh Δ shifting [G,U,T,N,m,f,a]
  let P := product T' m' f'
  let x := colVec (identityMat m') m' j
  have h := rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm
    (standard_column U' N' m' j hj))) (column_cap_at cap hj)
  have eq := matEq_trans (matEq_symm (matMul_assoc U' P x N' m' m' one))
    (standard_column _ _ _ _ hj)
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec eq)
    (product_length G' U' T' N' m' f' x a' sym piv e iso h)

theorem reduced_cap (G U T N m f a W : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G N) (piv : Γ ⊢[PRAAx] positivePivots G N)
    (e : Γ ⊢[PRAAx] commuting T m f) (iso : Γ ⊢[PRAAx] invariantFamily G U T N m f)
    (cap : Γ ⊢[PRAAx] columnCap G U N m a)
    (eq : Γ ⊢[PRAAx] matEq (matMul U (product T m f) N m m) W N m) :
    Γ ⊢[PRAAx] columnCap G W N m (bound a f) := by
  have b := product_cap G U T N m f a sym piv e iso cap
  unfold columnCap
  ipra_enter [hj] with [eq,b] using [subst_matEq,subst_matMul,subst_product,subst_columnCap,
    subst_rationalLE,subst_quadForm,subst_colVec,subst_bound]
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec (colVec_congr_matEq eq hj))
    (column_cap_at b hj)

#print axioms product_cap
#print axioms reduced_cap

end LeanProofs.IPRA.Analysis.RationalCyclicAction
