import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSignedTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramTransfer

/-! Bound an arbitrary rational filling matrix by the cap of its Gaussian embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalReciprocal (bound_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open TerminalGeneratorFilling (filling line)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def budget (F b N : PTm n) := cap (matrix F b N) b N

ipra_subst budget [subst_cap,subst_matrix]

theorem filling_bound (F b N : PTm n) :
    Γ ⊢[PRAAx] filling F b N (budget F b N) := by
  unfold filling line
  ipra_enter [hi,hj] using [subst_budget,subst_cell]
  exact bound_congr (matrix_lookup _ _ _ _ _ hi hj) (.eqRefl _) (.eqRefl _)
    (cap_at _ _ _ _ _ hi hj)

#print axioms filling_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
