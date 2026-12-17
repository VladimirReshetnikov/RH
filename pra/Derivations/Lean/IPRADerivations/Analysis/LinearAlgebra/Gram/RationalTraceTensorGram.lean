import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorRegular

/-! # The trace Gram matrix of a tensor basis -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalKroneckerProduct (matKron subst_matKron matKron_at kron_quo_lt lt_factor_right
  matTrace_matKron matMul_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_at subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h k i j : PTm n}

theorem tensor_gram_at (E F C D : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (h*k)) (hj : Γ ⊢[PRAAx] lt j (h*k)) :
    Γ ⊢[PRAAx] cell (basisTraceGram (tensorBasis E F h k) (matKron C D h h k k) (h*k)) i j ≐
      cell (matKron (basisTraceGram E C h) (basisTraceGram F D k) h h k k) i j := by
  have product := matEq_trans
    (matMul_congr_left (entry (tensorBasis E F h k) j) _ _ _ (tensor_regular E F C D hi))
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_of_eq (tensorBasis_at E F hj)))
      (matMul_matKron _ _ _ _ h h h k k k))
  refine (basisTraceGram_at _ _ _ _ _ hi hj).eqTrans ((matTrace_congr_matEq product).eqTrans ?_)
  refine (matTrace_matKron _ _ h k).eqTrans (Prf.eqTrans ?_ (matKron_at _ _ _ _ _ _ i j hi hj).eqSymm)
  exact multiply_congr (basisTraceGram_at E C h _ _ (kron_quo_lt hi) (kron_quo_lt hj)).eqSymm
    (basisTraceGram_at F D k _ _ (div_mod_at (lt_factor_right hi)).andE₂
      (div_mod_at (lt_factor_right hj)).andE₂).eqSymm

theorem tensor_gram (E F C D h k : PTm n) :
    Γ ⊢[PRAAx] matEq (basisTraceGram (tensorBasis E F h k) (matKron C D h h k k) (h*k))
      (matKron (basisTraceGram E C h) (basisTraceGram F D k) h h k k) (h*k) (h*k) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_basisTraceGram,subst_tensorBasis,
    subst_matKron]
  exact rationalEq_of_eq (tensor_gram_at _ _ _ _ hi hj)

#print axioms tensor_gram_at
#print axioms tensor_gram

end LeanProofs.IPRA.Analysis.RationalMetricGraph
