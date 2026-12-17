import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIndependentColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Bounds for columns tensored with the identity

Each lifted column lives on one copy. Its squared length in the lifted
metric equals the original squared length. Local integrality also passes
to a product of lifted maps whenever the original product is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalOrthogonalBasis (colVec subst_colVec rationalLE_of_rationalEq_left
  metricGram_diag_eq_quadForm)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm bilinearForm_congr_matEq)
open RationalArgmin (rationalEq subst_rationalLE)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_one_right rationalEq_of_eq rationalEq_recode rationalEq_trans
  rationalEq_symm)
open RationalIndependentColumns (columnCap subst_columnCap column_cap_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {ℓ F G V b k s a : PTm n}

theorem RationalIndependentColumns.cap_metric_congr {H : PTm n}
    (eq : Γ ⊢[PRAAx] matEq G H k k) (cap : Γ ⊢[PRAAx] columnCap G V k s a) :
    Γ ⊢[PRAAx] columnCap H V k s a := by
  unfold columnCap
  ipra_enter [hj] with [eq,cap] using
    [subst_matEq,subst_columnCap,subst_rationalLE,subst_quadForm,subst_colVec]
  exact rationalLE_of_rationalEq_left (bilinearForm_congr_matEq eq) (column_cap_at cap hj)

namespace RationalKroneckerProduct

theorem integral_id_right (N : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ)
    (hv : Γ ⊢[PRAAx] integralRect ℓ V k s) :
    Γ ⊢[PRAAx] integralRect ℓ (matKron V (identityMat N) k s N N) (k*N) (s*N) :=
  integralRect_matKron _ _ _ _ _ _ _ hp hv (integralRect_identityMat _ _ hp)

theorem product_id_right (F V b k s N : PTm n) :
    let I := identityMat N
    Γ ⊢[PRAAx] matEq (matMul (matKron F I b k N N) (matKron V I k s N N) (b*N) (k*N) (s*N))
      (matKron (matMul F V b k s) I b s N N) (b*N) (s*N) :=
  matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_right _ _ _))

theorem integral_product_id_right (N : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ)
    (hv : Γ ⊢[PRAAx] integralRect ℓ (matMul F V b k s) b s) :
    let I := identityMat N
    Γ ⊢[PRAAx] integralRect ℓ
      (matMul (matKron F I b k N N) (matKron V I k s N N) (b*N) (k*N) (s*N)) (b*N) (s*N) :=
  integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (product_id_right F V b k s N) (integral_id_right N hp hv)

theorem gram_id_right (G V k s N : PTm n) :
    let I := identityMat N
    Γ ⊢[PRAAx] matEq (metricGram (matKron G I k k N N) (matKron V I k s N N) (k*N) (s*N))
      (matKron (metricGram G V k s) I s s N N) (s*N) (s*N) :=
  matEq_trans (metricGram_matKron _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (metricGram_id_basis _ _))

theorem euclidean_gram_id_right (V k s N : PTm n) :
    let I := identityMat N
    Γ ⊢[PRAAx] matEq (metricGram (identityMat (k*N)) (matKron V I k s N N) (k*N) (s*N))
      (matKron (metricGram (identityMat k) V k s) I s s N N) (s*N) (s*N) :=
  matEq_trans (metricGram_congr_matEq (matEq_symm (matKron_id k N)) (matEq_refl _ _ _))
    (gram_id_right (identityMat k) V k s N)

variable {j N : PTm n}

theorem diagonal_id_right (A : PTm n) (hj : Γ ⊢[PRAAx] lt j (s*N)) :
    Γ ⊢[PRAAx] rationalEq (cell (matKron A (identityMat N) s s N N) j j)
      (cell A (quo j N) (quo j N)) := by
  have hr := (div_mod_at (x := j) (lt_factor_right hj)).andE₂
  have diag := identityMat_diag N _ _ hr hr (.eqRefl _)
  have entry := matKron_at A (identityMat N) s s N N j j hj hj
  exact rationalEq_trans (rationalEq_of_eq (entry.eqTrans
    ((multiply_congr (.eqRefl _) diag).eqTrans (multiply_one_right _)))) (rationalEq_recode _)

theorem column_length_id_right (G V k : PTm n) (hj : Γ ⊢[PRAAx] lt j (s*N)) :
    let I := identityMat N
    Γ ⊢[PRAAx] rationalEq (quadForm (matKron G I k k N N)
      (colVec (matKron V I k s N N) (k*N) j) (k*N)) (quadForm G (colVec V k (quo j N)) k) := by
  refine rationalEq_trans (rationalEq_symm (metricGram_diag_eq_quadForm _ _ _ _ _ hj)) ?_
  refine rationalEq_trans (matEq_at (gram_id_right G V k s N) hj hj) ?_
  exact rationalEq_trans (diagonal_id_right _ hj)
    (metricGram_diag_eq_quadForm G V k s _ (kron_quo_lt hj))

theorem column_cap_id_right (N : PTm n) (cap : Γ ⊢[PRAAx] columnCap G V k s a) :
    let I := identityMat N
    Γ ⊢[PRAAx] columnCap (matKron G I k k N N) (matKron V I k s N N) (k*N) (s*N) a := by
  dsimp only [columnCap]
  ipra_enter [hj] with [cap] using
    [subst_columnCap,subst_rationalLE,subst_quadForm,subst_colVec,subst_matKron,subst_identityMat]
  exact rationalLE_of_rationalEq_left (rationalEq_symm (column_length_id_right _ _ _ hj))
    (column_cap_at cap (kron_quo_lt hj))

theorem column_cap_identity (N : PTm n) (cap : Γ ⊢[PRAAx] columnCap (identityMat k) V k s a) :
    Γ ⊢[PRAAx] columnCap (identityMat (k*N)) (matKron V (identityMat N) k s N N) (k*N) (s*N) a :=
  RationalIndependentColumns.cap_metric_congr (matKron_id k N) (column_cap_id_right N cap)

theorem column_cap_gram_id_right (N : PTm n)
    (cap : Γ ⊢[PRAAx] columnCap (metricGram (identityMat b) F b k) V k s a) :
    let I := identityMat N
    let H := metricGram (identityMat (b*N)) (matKron F I b k N N) (b*N) (k*N)
    Γ ⊢[PRAAx] columnCap H (matKron V I k s N N) (k*N) (s*N) a :=
  RationalIndependentColumns.cap_metric_congr (matEq_symm (euclidean_gram_id_right F b k N))
    (column_cap_id_right N cap)

#print axioms integral_id_right
#print axioms integral_product_id_right
#print axioms column_length_id_right
#print axioms column_cap_identity
#print axioms column_cap_gram_id_right

end RationalKroneckerProduct
end LeanProofs.IPRA.Analysis
