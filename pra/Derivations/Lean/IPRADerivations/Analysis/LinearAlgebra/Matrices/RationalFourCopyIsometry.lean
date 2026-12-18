import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFourSquareFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIsometricFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence

/-! # An explicit rational orthonormal basis after four copies

Select independent columns of a symmetric idempotent. The doubled
pair of copies has a square rational Gram factor, allowing normalization
without any extraction of roots. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalQuaternion

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent selectedRank selected_factorization fixes_pivots select_prefix)
open RationalIsometricFactor (isometry subst_isometry isometry_of_gram)
open RationalKroneckerProduct (matKron subst_matKron matKron_id matKron_congr_matEq metricGram_matKron
  product_id_right symmetric_matKron)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric)
open RationalOrthogonalBasis (absorbBasis subst_absorbBasis subst_absorbRank absorbCols_kernel_complement
  positivePivots_congr_matEq positivePivots_zero)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r K A C : PTm n}

def copies (A m r : PTm n) := matKron A (identityMat (num 4)) m r (num 4) (num 4)

def normalize (A m r : PTm n) :=
  let T := frame (metricGram (identityMat m) A m r) r
  isometry (copies A m r) T (m*num 4) (r*num 4)

def fourColumns (K m : PTm n) :=
  normalize (absorbBasis (identityMat m) zero K m zero m) m (selectedRank (identityMat m) K m m)

ipra_subst copies [subst_matKron,subst_identityMat]
ipra_subst normalize [subst_isometry,subst_copies,subst_frame,subst_metricGram,subst_identityMat]
ipra_subst fourColumns [subst_normalize,subst_absorbBasis,subst_identityMat,selectedRank,subst_absorbRank]

theorem copies_gram (A m r : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (m*num 4)) (copies A m r) (m*num 4) (r*num 4))
      (copies (metricGram (identityMat m) A m r) r r) (r*num 4) (r*num 4) :=
  matEq_trans (metricGram_congr_matEq (matEq_symm (matKron_id _ _)) (matEq_refl _ _ _))
    (matEq_trans (metricGram_matKron _ _ _ _ _ _ _ _)
      (matKron_congr_matEq (matEq_refl _ _ _) (metricGram_id_basis _ _)))

theorem normalize_range
    (hs : Γ ⊢[PRAAx] symmetric K m)
    (fix : Γ ⊢[PRAAx] matEq (matMul K A m m r) A m r)
    (fac : Γ ⊢[PRAAx] matEq (matMul A C m r m) K m m)
    (hp : Γ ⊢[PRAAx] positivePivots (metricGram (identityMat m) A m r) r) :
    let V := normalize A m r
    let L := m*num 4
    let s := r*num 4
    Γ ⊢[PRAAx] matEq (matMul (transpose V L s) V s L s) (identityMat s) s s ⋏
      matEq (matMul V (transpose V L s) L s L) (copies K m m) L L := by
  have symG := metricGram_symmetric (Γ := Γ) _ A m r (sym m)
  have fixed := matEq_trans (product_id_right K A m m r (num 4))
    (matKron_congr_matEq fix (matEq_refl _ _ _))
  have prod := matEq_trans (product_id_right A C m r m (num 4))
    (matKron_congr_matEq fac (matEq_refl _ _ _))
  have eq := copies_gram (Γ := Γ) A m r
  have pos := positivePivots_congr_matEq (matEq_symm eq)
    (positivePivots_matKron _ _ _ _ symG hp (sym _) (pivots _))
  exact isometry_of_gram (symmetric_matKron _ _ _ _ hs (sym _)) fixed prod pos
    (matEq_trans eq (matEq_symm (frame_gram symG hp)))

theorem four_columns (hs : Γ ⊢[PRAAx] symmetric K m) (hi : Γ ⊢[PRAAx] idempotent K m) :
    let V := fourColumns K m
    let L := m*num 4
    let s := selectedRank (identityMat m) K m m*num 4
    Γ ⊢[PRAAx] matEq (matMul (transpose V L s) V s L s) (identityMat s) s s ⋏
      matEq (matMul V (transpose V L s) L s L) (copies K m m) L L := by
  let r := selectedRank (identityMat m) K m m
  have cols := select_prefix (Γ := Γ) _ K m m r (sym m) (pivots m) (le_refl r)
  have fac := selected_factorization (Γ := Γ) _ K m m (sym m) (pivots m)
  have pos := absorbCols_kernel_complement (Γ := Γ) _ zero K m zero m (sym m) (pivots m) (positivePivots_zero _)
  exact normalize_range hs (fixes_pivots hi cols.andE₂) fac.andE₂.andE₁ pos.andE₁

#print axioms four_columns

end LeanProofs.IPRA.Analysis.RationalQuaternion
