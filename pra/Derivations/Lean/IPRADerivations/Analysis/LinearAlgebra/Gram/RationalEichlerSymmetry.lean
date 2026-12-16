import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder

/-! # Pullback of a symmetrized form -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalDeterminantOrder (metricGram_add_metric)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalOptimalCarry (transpose_matMul transpose_transpose transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (transpose_matAdd metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H G b : PTm n}

def dual (G E b p : PTm n) := matMul (transpose E b p) G p b b

ipra_subst dual [subst_matMul,subst_transpose]

theorem transpose_dual (G E b p : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (dual G E b p) p b)
      (matMul (transpose G b b) E b b p) b p :=
  matEq_trans (transpose_matMul _ G p b b)
    (matMul_congr_right _ b b p (transpose_transpose E b p))

theorem transpose_gram (G E b p : PTm n) :
    Γ ⊢[PRAAx] matEq (transpose (metricGram G E b p) p p)
      (metricGram (transpose G b b) E b p) p p :=
  matEq_trans (transpose_matMul _ E p b p)
    (matEq_trans (matMul_congr_right _ p b p (transpose_dual G E b p))
      (matEq_symm (matMul_assoc _ _ E p b b p)))

theorem transpose_sum (h : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b) :
    Γ ⊢[PRAAx] matEq (transpose G b b) G b b :=
  matEq_trans (transpose_congr_matEq (matEq_symm h))
    (matEq_trans (transpose_matAdd _ _ b b) (matEq_trans
      (matAdd_congr_matEq (transpose_transpose H b b) (matEq_refl _ b b))
      (matEq_trans (matAdd_comm _ _ b b) h)))

theorem gram_sum (E p : PTm n) (h : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b) :
    Γ ⊢[PRAAx] matEq (matAdd (transpose (metricGram H E b p) p p) (metricGram H E b p) p p)
      (metricGram G E b p) p p :=
  matEq_trans (matAdd_congr_matEq (transpose_gram H E b p) (matEq_refl _ p p))
    (matEq_trans (matEq_symm (metricGram_add_metric _ H E b p))
      (metricGram_congr_matEq h (matEq_refl E b p)))

#print axioms transpose_sum
#print axioms gram_sum

end LeanProofs.IPRA.Analysis.RationalSplitColumn
