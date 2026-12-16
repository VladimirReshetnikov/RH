import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.FiniteSetCoproducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedImages

/-! # Column lengths under an extension of a basis

Measure columns after applying an arbitrary fixed matrix. Every column
comes from the old basis or the incoming block. Hence a common bound
survives without a factor for the number of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalBlockMatrices (subMat subst_subMat)
open RationalSelectedColumns (selected_at)
open RationalOrthogonalBasis (absorbIdxMatch subst_absorbIdxMatch colVec subst_colVec
  rationalLE_of_rationalEq_left)
open private colVec_eq_subMat_colVec quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalOrthogonalBasis (colVec_congr_matEq absorbBasis absorbRank absorbCols_kernel_complement)

theorem cap_congr {H V W L s a : PTm n}
    (eq : Γ ⊢[PRAAx] matEq V W L s) (cap : Γ ⊢[PRAAx] columnCap H V L s a) :
    Γ ⊢[PRAAx] columnCap H W L s a := by
  unfold columnCap
  ipra_enter [hj] with [eq,cap] using [subst_matEq,subst_columnCap,subst_rationalLE,
    subst_quadForm,subst_colVec]
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec (colVec_congr_matEq eq hj))
    (column_cap_at cap hj)

theorem cap_of_column {H T B V L m r u a i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j u)
    (equal : Γ ⊢[PRAAx] matEq (colVec B m i) (colVec V m j) m one)
    (cap : Γ ⊢[PRAAx] columnCap H (matMul T V L m u) L u a) :
    Γ ⊢[PRAAx] rationalLE (quadForm H (colVec (matMul T B L m r) L i) L) a := by
  have eq := matEq_trans (matEq_symm (column_mul T B L m r i hi))
    (matEq_trans (matMul_congr_right T L m one equal) (column_mul T V L m u j hj))
  exact rationalLE_of_rationalEq_left (quadForm_congr_vec (matEq_symm eq)) (column_cap_at cap hj)

theorem cap_extension {H T B V W L m u k idx c a : PTm n}
    (pre : Γ ⊢[PRAAx] matEq (subMat B zero zero m u) V m u)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c k)
    (old : Γ ⊢[PRAAx] columnCap H (matMul T V L m u) L u a)
    (pool : Γ ⊢[PRAAx] columnCap H (matMul T W L m k) L k a) :
    Γ ⊢[PRAAx] columnCap H (matMul T B L m (u+c)) L (u+c) a := by
  unfold columnCap
  ipra_enter [hj] with [pre,sel,old,pool] using
    [subst_matEq,subst_subMat,subst_absorbIdxMatch,subst_columnCap,subst_matMul,subst_rationalLE,
      subst_quadForm,subst_colVec]
  ipra_scope j sh Δ shifting [u]
  ipra_rcases lt_or_le j u' as ltj | gej with *
  · exact cap_of_column hj ltj (colVec_eq_subMat_colVec pre ltj) old
  · have pick := selected_at sel (LeanProofs.IPRA.Foundations.FiniteSetCoproducts.monus_lt gej hj)
    have eq := pick.andE₂
    ipra_rw [(eq_add_of_le gej).eqSymm] at eq using [subst_matEq,subst_colVec]
    exact cap_of_column hj pick.andE₁ eq pool

theorem absorbed_cap (G H T V W L m u k a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u)
    (old : Γ ⊢[PRAAx] columnCap H (matMul T V L m u) L u a)
    (pool : Γ ⊢[PRAAx] columnCap H (matMul T W L m k) L k a) :
    let B := absorbBasis G V W m u k
    let r := absorbRank G V W m u k
    Γ ⊢[PRAAx] columnCap H (matMul T B L m r) L r a := by
  dsimp only
  have h := absorbCols_kernel_complement G V W m u k sym piv pos
  dsimp only at h
  ipra_rcases h as ⟨_,_,size,pre,_,_,_,_,_,_,_,pick⟩
  ipra_rw [size] using [subst_columnCap,subst_matMul]
  exact cap_extension pre pick old pool

#print axioms absorbed_cap

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
