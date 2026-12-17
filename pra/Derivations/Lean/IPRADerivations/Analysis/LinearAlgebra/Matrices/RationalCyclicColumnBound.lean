import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound

/-! # Cyclic differences on a rectangular list of generators

Measure the original columns in the metric induced by a linear map.
Applying the differences before that map multiplies the squared length
bound by at most four per generator of the action, regardless of the
number of input columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq_left
  metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J U W L s k a : PTm n}

namespace RationalIndependentColumns

theorem column_pullback (J U W L s : PTm n) {j : PTm n} (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (quadForm J (colVec (matMul U W L s k) L j) L)
      (quadForm (metricGram J U L s) (colVec W s j) s) :=
  rationalEq_trans (rationalEq_symm (metricGram_diag_eq_quadForm _ _ _ _ _ hj))
    (rationalEq_trans (matEq_at (gram_product J U W L s k) hj hj)
      (metricGram_diag_eq_quadForm _ _ _ _ _ hj))

theorem column_cap_mul (cap : Γ ⊢[PRAAx] columnCap (metricGram J U L s) W s k a) :
    Γ ⊢[PRAAx] columnCap J (matMul U W L s k) L k a := by
  unfold columnCap
  ipra_enter [hj] with [cap] using
    [subst_columnCap,subst_metricGram,subst_rationalLE,subst_quadForm,subst_colVec,subst_matMul]
  exact rationalLE_of_rationalEq_left (rationalEq_symm (column_pullback _ _ _ _ _ hj))
    (column_cap_at cap hj)

theorem column_cap_gram (cap : Γ ⊢[PRAAx] columnCap J (matMul U W L s k) L k a) :
    Γ ⊢[PRAAx] columnCap (metricGram J U L s) W s k a := by
  unfold columnCap
  ipra_enter [hj] with [cap] using
    [subst_columnCap,subst_metricGram,subst_rationalLE,subst_quadForm,subst_colVec,subst_matMul]
  exact rationalLE_of_rationalEq_left (column_pullback _ _ _ _ _ hj) (column_cap_at cap hj)

end RationalIndependentColumns

namespace RationalCyclicAction

open RationalIndependentColumns (columnCap subst_columnCap column_cap_at column_cap_mul column_mul)

variable {T f : PTm n}

theorem product_gram_bound
    (sym : Γ ⊢[PRAAx] symmetric J L) (piv : Γ ⊢[PRAAx] positivePivots J L)
    (e : Γ ⊢[PRAAx] commuting T s f) (iso : Γ ⊢[PRAAx] invariantFamily J U T L s f)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram J U L s) W s k a) :
    Γ ⊢[PRAAx] columnCap (metricGram J U L s) (matMul (product T s f) W s s k) s k (bound a f) := by
  unfold columnCap
  ipra_enter [hj] with [sym,piv,e,iso,cap] using
    [subst_symmetric,subst_positivePivots,subst_commuting,subst_invariantFamily,subst_columnCap,
      subst_rationalLE,subst_quadForm,subst_metricGram,subst_colVec,subst_matMul,subst_product,subst_bound]
  ipra_scope j sh Δ shifting [J,U,T,W,L,s,k,f,a]
  let x := colVec W' s' j
  let P := product T' s' f'
  have original := rationalLE_of_rationalEq_left (rationalEq_symm (pullback J' U' x L' s'))
    (column_cap_at cap hj)
  have image := product_length J' U' T' L' s' f' x a' sym piv e iso original
  have col := column_mul P W' s' s' k' j hj
  exact rationalLE_of_rationalEq_left (rationalEq_trans (pullback J' U' _ L' s')
    (quadForm_congr_vec col)) image

theorem product_column_bound
    (sym : Γ ⊢[PRAAx] symmetric J L) (piv : Γ ⊢[PRAAx] positivePivots J L)
    (e : Γ ⊢[PRAAx] commuting T s f) (iso : Γ ⊢[PRAAx] invariantFamily J U T L s f)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram J U L s) W s k a) :
    Γ ⊢[PRAAx] columnCap J (matMul U (matMul (product T s f) W s s k) L s k) L k (bound a f) :=
  column_cap_mul (product_gram_bound sym piv e iso cap)

#print axioms column_cap_mul
#print axioms RationalIndependentColumns.column_cap_gram
#print axioms product_column_bound

end RationalCyclicAction
end LeanProofs.IPRA.Analysis
