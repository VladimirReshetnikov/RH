import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.ProjectedDifference
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCombinationCap

/-! # Squared length after an arbitrary lift of grid differences

Once the lift agrees on the grid with a matrix U, a uniform squared
length bound on columns of U costs at most 4^f. No assumption on
orthogonality or the rank of U is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalMatrixAlgebra
open RationalArithmetic (multiply subst_multiply)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIndependentColumns (columnCap subst_columnCap column_mul combination_cap)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm rationalLE_of_rationalEq_left)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec colVec_congr_matEq subst_colVec)
open SpreadRamifiedArray (unpack)
open SpreadRamifiedTensor (tensor_mass)
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_cap (H U Y N c z f a : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (sym : Γ ⊢[PRAAx] symmetric H N) (piv : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (cap : Γ ⊢[PRAAx] columnCap H U N (c*pw (succ z) f) a)
    (eq : let m := c*pw (succ z) f
      let k := c*pw z f
      Γ ⊢[PRAAx] matEq Y (matMul U (rational c z f) N m k) N k) :
    let t := natCode (pw two f)
    Γ ⊢[PRAAx] columnCap H Y N (c*pw z f) (multiply (multiply a t) t) := by
  dsimp only at eq
  unfold columnCap
  ipra_enter [hj] with [hc,hz,sym,piv,ha,cap,eq] using
    [subst_symmetric,subst_positivePivots,subst_rationalLE,subst_scalarZero,subst_columnCap,
      subst_matEq,subst_matMul,subst_rational,subst_quadForm,subst_colVec,subst_multiply,subst_natCode]
  ipra_scope j sh Δ shifting [U,H,Y,N,c,z,f,a]
  have prod := column_mul U' (rational c' z' f') N' (c'*pw (succ z') f') _ j hj
  have col := matEq_trans prod (colVec_congr_matEq (matEq_symm eq) hj)
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec col)
    (combination_cap unpack H' U' _ _ _ _ a' _ sym piv ha cap
      (signed_column c' z' f' j hj) (tensor_mass c' z' f' j hc hz hj))

theorem reduced_cap (H T G V A U N L r c z f a : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (sym : Γ ⊢[PRAAx] symmetric H N) (piv : Γ ⊢[PRAAx] positivePivots H N)
    (ha : Γ ⊢[PRAAx] rationalLE scalarZero a)
    (cap : Γ ⊢[PRAAx] columnCap H U N (c*pw (succ z) f) a)
    (eq : Γ ⊢[PRAAx] reduces T G V A U N L r c z f) :
    let t := natCode (pw two f)
    let k := c*pw z f
    let Y := projected G V A L r c z f
    Γ ⊢[PRAAx] columnCap H (matMul T Y N L k) N k (multiply (multiply a t) t) :=
  image_cap H U _ N c z f a hc hz sym piv ha cap (reduced_test T G V A U N L r c z f eq)

#print axioms reduced_cap

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
