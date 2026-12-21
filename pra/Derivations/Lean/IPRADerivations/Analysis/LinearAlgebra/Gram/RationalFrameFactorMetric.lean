import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramPullback

/-! # Transport of metrics and fixed columns through a factorization -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalGramPullback (metricGram_mul metricGram_pullback)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_metric {W G H L X Y B q : PTm n}
    (l : Γ ⊢[PRAAx] matEq (metricGram W L q q) W q q)
    (x : Γ ⊢[PRAAx] matEq (metricGram W X q q) G q q)
    (y : Γ ⊢[PRAAx] matEq (metricGram W Y q q) H q q)
    (f : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) B q q q) Y q q) :
    Γ ⊢[PRAAx] matEq (metricGram G B q q) H q q := by
  have left := matEq_trans (metricGram_mul X q l) x
  exact matEq_trans (matEq_symm (metricGram_pullback (matEq_symm f) left)) y

theorem factor_fixed {B X T Z q t r : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul B X q q t) X q t)
    (e : Γ ⊢[PRAAx] matEq (matMul X T q t r) Z q r) :
    Γ ⊢[PRAAx] matEq (matMul B Z q q r) Z q r :=
  matEq_trans (matMul_congr_right B q q r (matEq_symm e))
    (matEq_trans (matEq_symm (matMul_assoc B X T q q t r))
      (matEq_trans (matMul_congr_left T q t r h) e))

#print axioms factor_metric
#print axioms factor_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
