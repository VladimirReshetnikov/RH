import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.RationalDifferenceMatrix
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceMass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedEnergy

/-! # Simultaneous size, integrality and independence of grid columns

The same rational matrix works for all primes. Its Euclidean squared
length cap depends only on the number of axes, even with many copies
of a wide grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_order)
open RationalMatrixAlgebra (identityMat integralRect subst_identityMat)
open RationalIntegerNormalization (subst_normalize)
open RationalFullRankSolver (fullColumns)
open RationalSignedEnergy (signedColumn signed_norm)
open RationalIndependentColumns (columnCap)
open RationalOrthogonalBasis (colVec colVec_at subst_colVec rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalDivision (rationalEq_symm)
open SpreadRamifiedArray (unpack)
open SpreadRamifiedTensor (unitVector tensor subst_tensor subst_unitVector subst_val tensor_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_column (c z f j : PTm n) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    let m := c*pw (succ z) f
    let x := tensor c z f (unitVector (c*pw z f) j)
    Γ ⊢[PRAAx] signedColumn unpack (colVec (rational c z f) m j) m x := by
  intro m x
  unfold signedColumn x m
  ipra_enter [hi] with [hj] using [subst_cell,subst_colVec,subst_rational,subst_normalize,
    subst_val,subst_tensor,subst_unitVector]
  exact (colVec_at _ _ _ _ hi).eqTrans (signed_entry _ _ _ _ _ hi hj)

theorem column_bound (c z f j : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    let m := c*pw (succ z) f
    Γ ⊢[PRAAx] rationalLE (quadForm (identityMat m) (colVec (rational c z f) m j) m)
      (natCode (pw two f)) := by
  intro m
  have signed := signed_column c z f j hj
  exact rationalLE_of_rationalEq_left (rationalEq_symm (signed_norm unpack _ _ _ signed))
    (natCode_order _ _ (tensor_energy c z f j hc hz hj))

theorem source_columns (p c z f : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    let m := c*pw (succ z) f
    let k := c*pw z f
    let W := rational c z f
    Γ ⊢[PRAAx] fullColumns W m k ⋏ integralRect p W m k ⋏
      columnCap (identityMat m) W m k (natCode (pw two f)) := by
  intro m k W
  refine .andI (rational_rank c z f hc hz) (.andI (rational_integral p c z f hp) ?_)
  unfold columnCap W m k
  ipra_enter [hj] with [hc,hz] using [subst_colVec,subst_rational,subst_quadForm,
    subst_rationalLE,subst_identityMat,subst_natCode]
  exact column_bound _ _ _ _ hc hz hj

#print axioms column_bound
#print axioms source_columns

end LeanProofs.IPRA.Analysis.SpreadTensorMatrix
