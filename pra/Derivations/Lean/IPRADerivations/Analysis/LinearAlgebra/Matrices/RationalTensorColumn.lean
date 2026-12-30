import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Inserting a fixed vector into a tensor product

The map y ↦ x ⊗ y pulls the product metric back to the
metric of y multiplied by the squared length of x. The
metric in either factor may be singular. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalTensorColumn

open_ipra

open GaussianPolynomialDeterminantTerms (cell)
open RationalDivision (rationalEq_symm rationalEq_refl)
open RationalGramPullback (metricGram_id_basis)
open RationalKroneckerProduct (matKron subst_matKron matKron_congr_matEq matKron_scale_left
  metricGram_matKron)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_eq_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (kron_one_left)
open RationalPositiveDefiniteInverse (quadForm)
open RationalSingleBlock (one_by_one single_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def insert (x m s : PTm n) := matKron x (identityMat s) m one s s

ipra_subst insert [subst_matKron,subst_identityMat]

theorem one_scalar (A : PTm n) :
    Γ ⊢[PRAAx] matEq A (scaleMat (cell A zero zero) (identityMat one) one one) one one := by
  let c := cell A zero zero
  refine matEq_trans ?_ (matEq_symm (matEq_trans (scaleMat_eq_mul_left c _ _ _)
    (matMul_id_right _ _ _)))
  exact one_by_one (rationalEq_symm (single_cell c))

theorem insertion_gram (G H x m s : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (matKron G H m m s s) (insert x m s) (m*s) s)
      (scaleMat (quadForm G x m) H s s) s s := by
  have e := metricGram_matKron (Γ := Γ) G H x (identityMat s) m one s s
  have f := matKron_congr_matEq (one_scalar (Γ := Γ) (metricGram G x m one))
    (metricGram_id_basis H s)
  have g := matKron_scale_left (Γ := Γ) (quadForm G x m) (identityMat one) H one one s s
  have pull := matEq_trans e (matEq_trans f g)
  ipra_rw [one_mul s] at pull using [subst_matEq,subst_scaleMat,subst_metricGram]
  exact matEq_trans pull (scaleMat_congr_matEq (rationalEq_refl _) (kron_one_left H s s))

#print axioms one_scalar
#print axioms insertion_gram

end LeanProofs.IPRA.Analysis.RationalTensorColumn
