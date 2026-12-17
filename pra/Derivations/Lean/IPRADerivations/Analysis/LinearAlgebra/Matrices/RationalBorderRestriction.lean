import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalBorderedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction

/-! # Restrict a bilinear form on the initial summand

Extend a rectangular change of coordinates by the identity on the
last summand. The form need not be symmetric or nondegenerate. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (hcatMat vcatMat)
open RationalBlockPartitions (upper lower bot)
open RationalBlockTriangular (zeroMat matEq_vcatMat matEq_hcatMat matMul_vcat_left
  matMul_hcat_vcat matAdd_congr_matEq matAdd_zero_left matAdd_zero_right matMul_zero_left
  matMul_zero_right transpose_vcatMat transpose_hcatMat transpose_zeroMat transpose_identityMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect integer_mul integer_identity integer_vcat integer_hcat integer_zero)
open RationalLiftChainExchange (metricGram_right_factor metricGram_congr_matEq metricGram_split)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M I Y R r j h : PTm n}

def extend (I r j h : PTm n) :=
  vcatMat (hcatMat I (zeroMat r h) r j h) (lower j h) r h (j+h)

def restrictForm (M I r j h : PTm n) :=
  metricGram M (extend I r j h) (r+h) (j+h)

theorem extend_columns (I A B r j h m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (extend I r j h) (vcatMat A B j h m) (r+h) (j+h) m)
      (vcatMat (matMul I A r j m) B r h m) (r+h) m := by
  refine matEq_trans (matMul_vcat_left _ _ _ r h _ m) (matEq_vcatMat ?_ (bot A B j h m))
  exact matEq_trans (matMul_hcat_vcat _ _ _ _ r j h m)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ r m) (matMul_zero_left r h m B))
      (matAdd_zero_right _ r m))

theorem restrict_final (I R r j h m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (extend I r j h) (r+h) (j+h))
      (vcatMat (zeroMat r m) R r h m) (j+h) (r+h) m)
      (vcatMat (zeroMat j m) R j h m) (j+h) m := by
  have botT := matEq_trans (transpose_hcatMat (Γ := Γ) (zeroMat h j) (identityMat h) h j h)
    (matEq_vcatMat (transpose_zeroMat h j) (transpose_identityMat h))
  have endCols := matEq_trans (matMul_congr_left R (j+h) h m botT)
    (matEq_trans (matMul_vcat_left _ _ _ j h h m)
      (matEq_vcatMat (matMul_zero_left j h m R) (matMul_id_left R h m)))
  refine matEq_trans (matMul_congr_left _ _ _ _ (transpose_vcatMat _ _ r h (j+h)))
    (matEq_trans (matMul_hcat_vcat _ _ _ R (j+h) r h m) ?_)
  exact matEq_trans (matAdd_congr_matEq (matMul_zero_right _ _ _ _) endCols)
    (matAdd_zero_left _ _ _)

theorem restrict_last
    (last : Γ ⊢[PRAAx] matEq (matMul M
      (vcatMat (matMul I Y r j h) (identityMat h) r h h) (r+h) (r+h) h)
      (vcatMat (zeroMat r h) R r h h) (r+h) h) :
    Γ ⊢[PRAAx] matEq (matMul (restrictForm M I r j h)
      (vcatMat Y (identityMat h) j h h) (j+h) (j+h) h)
      (vcatMat (zeroMat j h) R j h h) (j+h) h := by
  have act := matEq_trans (matMul_congr_right M _ _ _ (extend_columns I Y (identityMat h) r j h h)) last
  refine matEq_trans (matMul_assoc _ _ _ (j+h) (r+h) (j+h) h)
    (matEq_trans (matMul_assoc _ _ _ (j+h) (r+h) (r+h) h) ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ act) (restrict_final I R r j h h)

theorem leading_gram (M r h : PTm n) :
    Γ ⊢[PRAAx] matEq (leading M r h) (metricGram M (initial r h) (r+h) r) r r := by
  have top := matEq_trans (transpose_vcatMat (Γ := Γ) (identityMat r) (zeroMat h r) r h r)
    (matEq_hcatMat (transpose_identityMat r) (transpose_zeroMat h r))
  exact matEq_symm (matEq_trans (metricGram_split M (initial r h) (r+h) r)
    (matMul_congr_left _ _ _ _ top))

theorem restrict_leading (M I r j h : PTm n) :
    Γ ⊢[PRAAx] matEq (leading (restrictForm M I r j h) j h)
      (metricGram (leading M r h) I r j) j j := by
  have lhs := matEq_trans (extend_columns (Γ := Γ) I (identityMat j) (zeroMat h j) r j h j)
    (matEq_vcatMat (matMul_id_right I r j) (matEq_refl _ h j))
  have rhs := matEq_trans (matMul_vcat_left (Γ := Γ) (identityMat r) (zeroMat h r) I r h r j)
    (matEq_vcatMat (matMul_id_left I r j) (matMul_zero_left h r j I))
  refine matEq_trans (leading_gram _ j h)
    (matEq_trans (matEq_symm (metricGram_right_factor M (extend I r j h) (initial j h) _ _ _)) ?_)
  refine matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _) (matEq_trans lhs (matEq_symm rhs))) ?_
  exact matEq_trans (metricGram_right_factor M (initial r h) I (r+h) r j)
    (metricGram_congr_matEq (matEq_symm (leading_gram M r h)) (matEq_refl I r j))

theorem integer_restrict (im : Γ ⊢[PRAAx] integerMatrix M (r+h))
    (ii : Γ ⊢[PRAAx] integerRect I r j) :
    Γ ⊢[PRAAx] integerMatrix (restrictForm M I r j h) (j+h) := by
  have e := integer_vcat (integer_hcat ii (integer_zero r h))
    (integer_hcat (integer_zero h j) (integer_identity h))
  exact integer_mul (integer_mul (integer_transpose e) im) e

#print axioms restrict_last
#print axioms restrict_leading
#print axioms integer_restrict

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
